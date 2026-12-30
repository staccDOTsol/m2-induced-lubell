"""Strict Lean 4.37.1 standalone module gate. Run at checkout root."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
from importlib.metadata import version
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

PIN = 'leanprover/lean4:v4.37.1'
CONTRACT = 'ci/contract.json'
WORKFLOW = '.github/workflows/lean-and-companion-ci.yml'
ROOT = Path.cwd()
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
FLAT_ROOTS = ('r3_exact', 'R4Exact')
HEARTBEATS = {'R3Lambda6': 400000, 'R3Cut15Final': 2000000, 'R3Theorem': 800000}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique(pairs):
    obj = {}
    for key, val in pairs:
        require(key not in obj, f'duplicate key {key}')
        obj[key] = val
    return obj


def integrity():
    files = set()
    for directory, dirs, names in os.walk('.'):
        if directory == '.' and '.git' in dirs:
            dirs.remove('.git')
        for name in dirs + names:
            path = Path(directory, name)
            require(not path.is_symlink(), f'unexpected symlink {path}')
        files.update(str(Path(directory, name)) for name in names)
    listed = set()
    for line in Path('SHA256SUMS.txt').read_text().splitlines():
        match = re.fullmatch(r'[0-9a-f]{64}  (.+)', line)
        require(match, f'bad manifest line {line!r}')
        path = match[1]
        require(path in files and path not in listed and path != 'SHA256SUMS.txt',
                f'noncanonical, duplicate or missing file {path}')
        listed.add(path)
    missing = files - listed - {'SHA256SUMS.txt'}
    require(not missing, f'unlisted files {sorted(missing)}')
    require({WORKFLOW, CONTRACT, 'ci/verify.py', 'lean-toolchain'} <= listed, 'gate files missing')
    subprocess.run(['shasum', '-a', '256', '--check', '--strict', 'SHA256SUMS.txt'], check=True)
    return listed


# Inspect compiled declarations directly. No name extraction from source
# and no matching pretty-printed messages on stdout.
PROBE = r"""import Lean
import MODULE
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing module"
  let mut rows : Array Json := #[]
  for name in env.header.moduleData[idx.toNat]!.constNames do
    match (← getConstInfo name) with
    | .axiomInfo _ => throwError "custom axiom {name}"
    | .thmInfo _ =>
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unapproved axiom {ax} in {name}"
      rows := rows.push (toJson (name.toString, axs.map fun a => a.toString))
    | _ => pure ()
  IO.FS.writeFile "observed.json" (Json.arr rows).compress
"""


# Checked against the imported declarations, independently of axiom equality.
SIGNATURES = {
    'M2ExactRamsey': """
open M2ExactRamsey
example : is2C2FreeList witness6 = true := witness6_valid
example : lubellNum6 witness6 = 1056 := witness6_weight
""",
    'R3Theorem': """
open R3Exact
example : R3StarLowerCert.isPartition30 = true := r3_star_eq_6.1.1
example (F : List Nat) (hnd : F.Nodup) (hs : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62)
    (hf : isFishburnProp F) : sumW6 F ≤ 88 := lambda6_le_88 F hnd hs hf
example (c : Nat → Nat) (hc : ∀ x ∈ b6Domain, c x < 3)
    (hf : ∀ k, k < 3 → isFishburnProp (b6Domain.filter (fun x => c x == k))) :
    False := r3_star_eq_6.2 c hc hf
""",
    'R4Theorem': """
open R4Exact
example : b7Domain = List.range' 1 126 := rfl
example : sumW7 b7Domain = 630 := total_b7_weight
example (F : List Nat) (hnd : F.Nodup) (hs : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 126)
    (hf : isFishburnProp F) : sumW7 F ≤ 157 := lambda7_le_157 F hnd hs hf
example :
    (∃ col : Nat → Nat, (∀ x, 1 ≤ x → x ≤ 62 → col x < 4) ∧
      (∀ a b c d, 1 ≤ a → a ≤ 62 → 1 ≤ b → b ≤ 62 → 1 ≤ c → c ≤ 62 → 1 ≤ d → d ≤ 62 →
        col a = col b → col a = col c → col a = col d → isInduced2C2 a b c d = false)) ∧
    (∀ col : Nat → Nat, (∀ x ∈ b7Domain, col x < 4) →
      ∃ a b c d, a ∈ b7Domain ∧ b ∈ b7Domain ∧ c ∈ b7Domain ∧ d ∈ b7Domain ∧
        col a = col b ∧ col a = col c ∧ col a = col d ∧ isInduced2C2 a b c d = true) :=
  r4_star_eq_7
""",
}


def compile_proofs(proofs, temp):
    require(any(proofs.values()), 'empty theorem contract')
    temp.mkdir()
    build = temp / 'build'
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN)
    lean = ['lean', '-DwarningAsError=true', '-DautoImplicit=false']
    for path, expected in proofs.items():
        require(re.fullmatch(r'[a-zA-Z][a-zA-Z0-9_]*(/[a-zA-Z][a-zA-Z0-9_]*)*\.lean', path),
                f'unsupported module path {path}')
        require(isinstance(expected, dict), f'expected theorem map in {path}')
        for name, axs in expected.items():
            require(isinstance(axs, list) and len(set(axs)) == len(axs)
                    and set(axs) <= STANDARD, f'invalid axiom contract for {name}')
        # Both Ramsey proofs use flat imports within their own Lean roots.
        directory, _, relative = path.partition('/')
        local = relative if directory in FLAT_ROOTS else path
        module = local[:-5].replace('/', '.')
        dest = build / local
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(path, dest)
        # R4Theorem scopes maxRecDepth 4096 to cover7_weights (decide +kernel).
        # Keep that local limit in the proof, with all compiler checks enabled.
        opts = [f'-DmaxHeartbeats={HEARTBEATS[module]}'] if module in HEARTBEATS else []
        print(f'Compiling {path}', flush=True)
        subprocess.run([*lean, *opts, '-o', local[:-5] + '.olean', local],
                       cwd=build, env=env, check=True, timeout=2400)
        probe = temp / 'BackfillAudit.lean'
        probe.write_text(PROBE.replace('MODULE', module) + SIGNATURES.get(module, ''))
        result = temp / 'observed.json'
        result.unlink(missing_ok=True)
        subprocess.run([*lean, probe.name], cwd=temp, env=env, check=True, timeout=240)
        observed = unique(json.loads(result.read_text()))
        for name in sorted(observed.keys() | expected.keys()):
            actual, wanted = observed.get(name), expected.get(name)
            require(actual is not None and wanted is not None and sorted(actual) == sorted(wanted),
                    f'{path} {name} expected {wanted}, observed {actual}')
        print(f'{path} exact axiom sets matched for {len(observed)} theorems', flush=True)


def check_coloring(temp, file, n, colors):
    fresh = temp / Path(file).name
    require(fresh.read_bytes() == Path(file).read_bytes(), f'{file} differs from fresh output')
    model = json.loads(fresh.read_text(), object_pairs_hook=unique)
    require(set(model) == {str(x) for x in range(1, 2**n - 1)}
            and all(type(c) is int and 0 <= c < colors for c in model.values()),
            f'invalid coloring {file}')
    lean = Path(f'R{colors}StarLowerCert.lean').read_text()
    for c in range(colors):
        classes = re.findall(rf'^def class{c} : List Nat := (\[.*\])$', lean, re.M)
        require(len(classes) == 1 and json.loads(classes[0]) ==
                sorted(int(x) for x, color in model.items() if color == c),
                f'{file} differs from Lean class {c}')


def reject_missing_checker(temp):
    # Regression for the original false pass. Exercise the actual entry point
    # without its C++ source, independently of the positive output contract.
    verifier = 'verify_m2_lubell.py'
    shutil.copyfile(ROOT / verifier, temp / verifier)
    run = subprocess.run([sys.executable, '-I', '-B', verifier], cwd=temp,
                         capture_output=True, timeout=300, stdin=subprocess.DEVNULL)
    require(run.returncode != 0 and b'm2_cross_int_test.cpp' in run.stderr
            and b'ALL_CHECKS_PASSED' not in run.stdout, 'missing checker was not rejected')
    print('Missing C++ checker rejected', flush=True)


def smoke(tests, proofs, sources, temp):
    require(isinstance(tests, list), 'smoke must be an array')
    require(sorted(t['args'] for t in tests if t['source'] == 'm2_cross_int_test.cpp')
            == [['5', '2'], ['6', '2'], ['6', '3']], 'missing or duplicate pair invocation')
    require(version('python-sat') == '1.9.dev28', 'requires python-sat==1.9.dev28')
    temp.mkdir()
    reject_missing_checker(temp)
    programs = {}
    for index, test in enumerate(tests):
        require({'source', 'args', 'stderr'} <= test.keys() and
                test.keys() <= {'source', 'args', 'stdout', 'stderr', 'embedded'},
                f'bad smoke entry {index}')
        src, args = test['source'], test['args']
        require(src in sources and isinstance(args, list) and all(isinstance(x, str) for x in args),
                f'bad invocation {index}')
        if src not in programs:
            if src.endswith('.cpp'):
                binary = temp / f'companion{index}'
                subprocess.run(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra',
                                '-Werror', str(ROOT / src), '-o', str(binary)],
                               check=True, timeout=240)
                programs[src] = [str(binary)]
            else:
                programs[src] = [sys.executable, '-I', '-B', str(ROOT / src)]
        run = subprocess.run([*programs[src], *args], capture_output=True,
                             cwd=temp, timeout=600, stdin=subprocess.DEVNULL)
        print(src, args, 'exit', run.returncode, 'stdout bytes', len(run.stdout),
              'stderr bytes', len(run.stderr), flush=True)
        require(run.returncode == 0, (run.stdout + run.stderr)[-2000:])
        for stream in ['stdout', 'stderr']:
            data = getattr(run, stream).decode('utf-8')
            if stream == 'stdout' and 'embedded' in test:
                require('stdout' not in test, 'ambiguous stdout rule')
                file, start, end = test['embedded']
                require(file in proofs and start and end and start != end, 'invalid embedded region')
                text = Path(file).read_bytes().decode('utf-8')
                require(text.count(start) == text.count(end) == 1, 'nonunique region')
                left, right = text.index(start), text.index(end)
                require(left < right and data == text[left:right+len(end)], 'certificate differs')
            else:
                pattern = test[stream]
                require(isinstance(pattern, str) and re.fullmatch(pattern, data),
                        f'{src} unexpected {stream} {data[:1000]!r}')
            if stream == 'stdout':
                require(data.strip(), 'empty smoke output')
            if data and len(data) < 3000:
                print(data, end='')
        if src == 'n7_and_r4/r4_b6/gen_b6_cnf.cpp':
            require(hashlib.sha256((temp / 'b6_4col.cnf').read_bytes()).hexdigest() ==
                    'e69c36c018107108d08da228aeb105ccbc5acffa5350be7352f2da8e8dd46d2c',
                    'unexpected B6 CNF')
        elif src == 'n7_and_r4/r4_b6/solve_b6.py':
            check_coloring(temp, 'n7_and_r4/r4_b6/coloring_cadical195.json', 6, 4)
        elif src == 'n7_and_r4/r5_b7/sa_r5_b7.cpp':
            check_coloring(temp, 'n7_and_r4/r5_b7/coloring_k5.json', 7, 5)
    require(set(programs) == sources, f'untested companions {sources - set(programs)}')


def main():
    require(len(sys.argv) == 1, 'usage: python3 -I -B ci/verify.py')
    files = integrity()
    require(Path('lean-toolchain').read_text().strip() == PIN, 'wrong Lean pin')
    contract = json.loads(Path(CONTRACT).read_text(), object_pairs_hook=unique)
    require(contract.keys() == {'proofs', 'smoke'}, 'invalid contract keys')
    proofs = contract['proofs']
    require(isinstance(proofs, dict) and set(proofs) == {f for f in files if f.endswith('.lean')},
            'proofs must enumerate every Lean source exactly once')
    sources = {f for f in files if f.endswith(('.py', '.cpp'))} - {'ci/verify.py'}
    with tempfile.TemporaryDirectory() as scratch:
        temp = Path(scratch)
        # Preserve the reviewed order within each independent build. Lambda6LYM
        # imports M2ExactRamsey and therefore belongs to the root build.
        stacks = {name: {} for name in ('root', 'lambda', *FLAT_ROOTS)}
        for path, expected in proofs.items():
            directory = path.partition('/')[0]
            stack = directory if directory in FLAT_ROOTS else 'root'
            if directory == 'lambda6_lean' and path != 'lambda6_lean/Lambda6LYM.lean':
                stack = 'lambda'
            stacks[stack][path] = expected
        with ThreadPoolExecutor(max_workers=len(stacks)) as pool:
            jobs = [pool.submit(compile_proofs, group, temp / name)
                    for name, group in stacks.items()]
            smoke(contract['smoke'], proofs, sources, temp / 'companions')
            for job in jobs:
                job.result()
    require(integrity() == files, 'checkout file list changed')
    print(f"Verified {len(proofs)} Lean modules, {sum(map(len, proofs.values()))} theorem "
          f"records and {len(contract['smoke'])} companion runs.")


if __name__ == '__main__':
    main()
