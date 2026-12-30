import json, sys, time
from pysat.formula import CNF
from pysat.solvers import Solver

if not __debug__:
    raise SystemExit("Python assertions must be enabled")
solver_name = sys.argv[1] if len(sys.argv) > 1 else "cadical195"
cnf = CNF(from_file="b6_4col.cnf")
print(f"[{solver_name}] loaded {cnf.nv} vars, {len(cnf.clauses)} clauses", flush=True)
t0 = time.time()
with Solver(name=solver_name, bootstrap_with=cnf.clauses, use_timer=True) as s:
    res = s.solve()
    dt = time.time() - t0
    print(f"[{solver_name}] result={res} time={dt:.3f}s stats={s.accum_stats()}", flush=True)
    if res is not True:
        raise SystemExit("No satisfying B6 coloring")
    model = set(s.get_model())
    col = {}
    for i in range(62):
        chosen = [c for c in range(4) if (i * 4 + c + 1) in model]
        assert len(chosen) == 1
        col[i + 1] = chosen[0]
    out = f"coloring_{solver_name}.json"
    with open(out, "w") as f:
        json.dump(col, f)
    print(f"[{solver_name}] WROTE {out}", flush=True)
