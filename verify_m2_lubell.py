#!/usr/bin/env python3
"""Exact verifier (Python fractions.Fraction and a fresh C++17 pair search)
for the induced M_2 = 2C_2 Lubell problem and induced poset Ramsey number
R_k^*(B | M_2).

Checks:
  1. Exact n = 4: max lambda_4(F) = 3/2 = M_4, unique histograms (1,6,1) and (2,3,2)
  2. Exact n = 4 non-2-colorability: 0 valid 2-colorings of 2^[4] \\ {empty, [4]}
     => R_2^*(B | M_2) <= 4 (and B_3 has 44 valid 2-colorings => R_2^*(B | M_2) = 4)
  3. Exact n = 5: max lambda_5(F) = 3/2 = M_5 (independent S_k-orbit + exhaustive check)
     => independent Lubell-weight upper bound 2 * M_5 = 3 < 4 on B_5
  4. Exact n = 6 witness [1, 1, 20, 1, 1] attaining lambda_6 = 22/15 = M_6
  5. Exact r = 1 Kill Lemma for all 2 <= n <= 20, 1 <= p <= n, 1 <= k <= n - 1
  6. Exact r = 2 small-pair checks (n, p) in {(5,2), (6,2), (6,3)} for B_p bound
  7. Exact S*-coupling inequality for all 4 <= n <= 30, k = floor(n/2), 1 <= a <= k, 1 <= b <= n - k
  8. Exact Ramsey sum bound k * M_{k+3} < k + 2 for all 2 <= k <= 100
  9. Negative controls: verifies that known illegal families (including [3,0,3] on n=4
     and the earlier off-by-one witness6 containing 62) are rejected.
"""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import json
import math
import os
import re
import subprocess
import sys
import tempfile


def is_induced_2c2_free(F):
    """Fishburn interval-order criterion: strict upsets totally ordered by inclusion."""
    ups = [frozenset(y for y in F if x != y and (x & y) == x) for x in F]
    for i in range(len(ups)):
        for j in range(i + 1, len(ups)):
            if not (ups[i] <= ups[j] or ups[j] <= ups[i]):
                return False
    return True


def lubell(n, F):
    return sum((Fraction(1, math.comb(n, x.bit_count())) for x in F), Fraction(0))


def M_val(n):
    return 1 + sum((Fraction(1, math.comb(n, r)) for r in range(1, n)), Fraction(0)) - Fraction(1, math.comb(n, n // 2))


def check_n4():
    U = list(range(1, 15))
    best = Fraction(0)
    opt_hists = set()
    two_color_hits = 0
    for mask in range(1 << 14):
        F = [U[i] for i in range(14) if (mask >> i) & 1]
        w = lubell(4, F)
        if w >= Fraction(3, 2) and is_induced_2c2_free(F):
            if w > best:
                best = w
                opt_hists = {tuple(sum(1 for x in F if x.bit_count() == r) for r in (1, 2, 3))}
            elif w == best:
                opt_hists.add(tuple(sum(1 for x in F if x.bit_count() == r) for r in (1, 2, 3)))
            if w == Fraction(3, 2):
                F2 = [U[i] for i in range(14) if not ((mask >> i) & 1)]
                if is_induced_2c2_free(F2):
                    two_color_hits += 1
    assert best == Fraction(3, 2) == M_val(4), (best, M_val(4))
    assert opt_hists == {(1, 6, 1), (2, 3, 2)}, opt_hists
    assert two_color_hits == 0, two_color_hits
    # Verify B_3 has valid avoiding 2-colorings (so R_2^*(B | M_2) >= 4, hence = 4)
    U3 = list(range(1, 7))
    b3_hits = 0
    for mask in range(1 << 6):
        F1 = [U3[i] for i in range(6) if (mask >> i) & 1]
        F2 = [U3[i] for i in range(6) if not ((mask >> i) & 1)]
        if is_induced_2c2_free(F1) and is_induced_2c2_free(F2):
            b3_hits += 1
    assert b3_hits == 44, b3_hits
    return {"max_lubell": str(best), "M_4": str(M_val(4)), "opt_hists": sorted(opt_hists), "b4_two_colorings": two_color_hits, "b3_two_colorings": b3_hits, "R2_star": 4}


def check_n5():
    """Exact verification of M_5 = 3/2 via Fishburn maximal-upset decomposition."""
    w5 = {1: Fraction(1, 5), 2: Fraction(1, 10), 3: Fraction(1, 10), 4: Fraction(1, 5)}
    target = Fraction(16, 10)  # any family beating 3/2 = 15/10 has weight >= 16/10

    def canon_mask(H, k):
        best = None
        for p in permutations(range(k)):
            m = 0
            for x in H:
                nx = 0
                for i in range(k):
                    if (x >> i) & 1:
                        nx |= (1 << p[i])
                m |= (1 << nx)
            if best is None or m < best:
                best = m
        return best

    # k = 2: w(H) <= 2/5, w(M_1) + w(A) <= 1 by LYM => total <= 7/5 < 3/2
    k2_ub = Fraction(2, 5) + Fraction(1)
    assert k2_ub < target

    orbit_stats = {}
    expected = {3: (3, 49), 4: (122, 1256)}
    for k in (3, 4):
        M1 = (1 << k) - 1
        elts = list(range(1, M1))
        orbits = {}
        for mask in range(1, 1 << len(elts)):
            H = [elts[i] for i in range(len(elts)) if (mask >> i) & 1]
            wH = sum((w5[x.bit_count()] for x in H), Fraction(0))
            if wH < Fraction(6, 10):
                continue
            if not is_induced_2c2_free(H):
                continue
            c = canon_mask(H, k)
            if c not in orbits:
                orbits[c] = (H, wH)
        ap = [x for x in range(1, 31) if (x & M1) != x and (x & M1) != M1]
        hits = 0
        nodes = 0
        for H, wH in orbits.values():
            need = target - wH - w5[k]
            hups = {x: {y for y in H if x != y and (x & y) == x} for x in H}
            req = {x: {z for z in H if z != x and hups[x] < hups[z]} for x in H}
            cands = []
            for y in ap:
                d = frozenset(x for x in H if (x & y) == x)
                if all(req[x] <= d for x in d):
                    cands.append((y, d, w5[y.bit_count()]))
            cands.sort(key=lambda t: -t[2])
            nc = len(cands)
            compat = [0] * nc
            for i in range(nc):
                yi, di, _ = cands[i]
                for j in range(nc):
                    if i == j:
                        continue
                    yj, dj, _ = cands[j]
                    if ((yi & yj) == yi) or ((yi & yj) == yj):
                        continue
                    if di <= dj or dj <= di:
                        compat[i] |= (1 << j)

            def dfs(avail, cur):
                nonlocal hits, nodes
                nodes += 1
                if cur >= need:
                    hits += 1
                    return
                if avail == 0:
                    return
                ub = Fraction(0)
                t = avail
                while t:
                    b = t & -t
                    ub += cands[b.bit_length() - 1][2]
                    t ^= b
                if cur + ub < need:
                    return
                b = avail & -avail
                i = b.bit_length() - 1
                rest = avail ^ b
                dfs(rest & compat[i], cur + cands[i][2])
                dfs(rest, cur)

            dfs((1 << nc) - 1, Fraction(0))
        assert (len(orbits), nodes) == expected[k] and hits == 0, (k, len(orbits), nodes, hits)
        orbit_stats[f"k={k}"] = {"orbits": len(orbits), "dfs_nodes": nodes, "counterexamples": hits}

    assert set(orbit_stats) == {"k=3", "k=4"}
    # Verify extremal witness [1, 10, 1, 1]
    w5_wit = [1, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 7, 15]
    assert len(w5_wit) == len(set(w5_wit))
    assert is_induced_2c2_free(w5_wit)
    assert lubell(5, w5_wit) == Fraction(3, 2) == M_val(5)
    assert 2 * M_val(5) == Fraction(3) < Fraction(4)
    return {"max_lubell": "3/2", "M_5": str(M_val(5)), "witness_val": str(lubell(5, w5_wit)), "orbits": orbit_stats}


def check_n6_witness():
    l3 = [x for x in range(1, 63) if x.bit_count() == 3]
    w6 = [1, 3] + l3 + [15, 31]
    assert len(w6) == 24 and len(set(w6)) == 24
    assert is_induced_2c2_free(w6)
    val = lubell(6, w6)
    assert val == Fraction(22, 15) == M_val(6), (val, M_val(6))
    return {"witness_size": len(w6), "val": str(val), "M_6": str(M_val(6))}


def check_r1_kill():
    cnt = 0
    for n in range(2, 21):
        for p in range(1, n + 1):
            for k in range(1, n):
                q1 = sum(math.comb(n - p, k - t) for t in range(min(p, k) + 1) if k - t <= n - p)
                assert n * q1 <= (n - p + 1) * math.comb(n, k), (n, p, k, q1)
                cnt += 1
    assert cnt == 2660, cnt
    return {"pairs_checked": cnt}


# Independent enumeration by nested strict *downsets* gives the number of
# survivors in each single rank and the joint counts by |A| + |Y|, from zero.
PAIR_COUNTS = {
    # (one-rank survivors, joint histogram, prefix Ferrers histogram)
    (5, 2): (240, [1, 20, 154, 570, 1104, 1160, 647, 211, 32],
             [1, 14, 91, 364, 926, 1420, 1200, 486, 86]),
    (6, 2): (3968, [1, 30, 371, 2368, 8655, 19422, 28019, 26810, 17123, 6878, 1598, 214, 14],
             [1, 22, 231, 1540, 6844, 20112, 38450, 47228, 36788, 17700, 4896, 724, 46]),
    (6, 3): (536, [1, 30, 291, 1250, 2718, 3240, 2149, 741, 114],
             [1, 14, 91, 364, 953, 1642, 1854, 1326, 542, 96]),
}


def check_search(n, p, bound, kind, tests, hist, line):
    best = len(hist) - 1
    expected = f"{kind} tested={tests} max={best} hist={','.join(map(str, hist))} witness="
    match = re.fullmatch(re.escape(expected) + r"([1-9][0-9]{0,19})", line)
    if not match:
        raise ValueError(f"Invalid {kind} result ({n},{p}): {line!r}")
    mask = int(match[1])
    witness = [x for x in range(1 << n) if mask >> x & 1]
    family = witness
    if kind == "joint":
        family = [1 << i for i in range(p)] + witness
    else:
        prefixes = {(1 << t) - 1 for t in range(p + 1)}
        if any((x & ((1 << p) - 1)) not in prefixes for x in witness):
            raise ValueError(f"Invalid prefix witness ({n},{p}): {mask}")
    if (mask.bit_count() != len(witness) or len(witness) != best or best > bound
            or any(x.bit_count() not in (2, n - 2) for x in witness)
            or not is_induced_2c2_free(family)):
        raise ValueError(f"Invalid maximizing family ({n},{p}): {mask}")
    return {"tested": tests, "valid": sum(hist), "max": best, "witness": witness}


def check_r2_small_pairs():
    """Check the joint Fishburn family F_1 ∪ A ∪ Y at ranks 1, 2, n-2."""
    source = Path(__file__).resolve().with_name("m2_cross_int_test.cpp")
    results = {}
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "pair"
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O2", "-Wall",
                        "-Wextra", "-Werror", str(source), "-o", str(binary)],
                       cwd=directory, check=True, timeout=240)
        for (n, p), (survivors, joint, ferrers) in PAIR_COUNTS.items():
            run = subprocess.run([str(binary), str(n), str(p)], cwd=directory, check=True,
                                 stdin=subprocess.DEVNULL, capture_output=True, timeout=120)
            bound = math.comb(n, 2) + 1 - Fraction((p - 1) * (n - 1), 2)
            subsets = 1 << math.comb(n, 2)
            header = (f"n={n} p={p} 2B={2 * bound} A={survivors}/{subsets} "
                      f"Y={survivors}/{subsets}")
            lines = run.stdout.decode("ascii").split("\n")
            if run.stderr or len(lines) != 4 or lines[0] != header or lines[-1]:
                raise ValueError(f"Invalid pair result ({n},{p}): {run.stdout!r} {run.stderr!r}")
            # At rank r, each prefix length t leaves r-t elements outside [p].
            bits = sum(math.comb(n - p, r - t) for r in (2, n - 2)
                       for t in range(min(p, r) + 1))
            results[f"({n},{p})"] = {
                "B_p": str(bound), "subsets_per_rank": subsets,
                "joint": check_search(n, p, bound, "joint", survivors**2, joint, lines[1]),
                "ferrers": check_search(n, p, bound, "ferrers", 1 << bits, ferrers, lines[2]),
            }
    if set(results) != {"(5,2)", "(6,2)", "(6,3)"}:
        raise ValueError("Incomplete r=2 pair coverage")
    return results


def check_s_star_coupling():
    cnt = 0
    ties = []
    for n in range(4, 31):
        k = n // 2
        m = n - k
        for a in range(1, k + 1):
            for b in range(1, m + 1):
                x, y = a - 1, b - 1
                lhs = x * m * (m + 1) + y * k * (k + 1) + k * m * (x * y)
                rhs = k * m * (x * m + y * k)
                assert lhs <= rhs, (n, a, b, lhs, rhs)
                if lhs == rhs and (x > 0 or y > 0):
                    ties.append((n, a, b))
                cnt += 1
    assert cnt == 2357 and ties == [(4, 2, 2)], (cnt, ties)
    return {"triples_checked": cnt, "non_zero_ties": ties}


def check_ramsey_sum():
    checked = 0
    for k in range(2, 101):
        n = k + 3
        val = k * M_val(n)
        assert val < Fraction(k + 2), (k, val)
        checked += 1
    assert checked == 99, checked
    return {"k_range": "2..100", "k2_val": str(2 * M_val(5)), "k3_val": str(3 * M_val(6)), "k4_val": str(4 * M_val(7))}


def check_negative_controls():
    # [3, 0, 3] on n = 4 has weight 3/2 but contains induced 2C_2
    bad4 = [1, 2, 4, 15 ^ 1, 15 ^ 2, 15 ^ 4]
    assert lubell(4, bad4) == Fraction(3, 2)
    assert not is_induced_2c2_free(bad4)
    # Off-by-one witness6 with 62 instead of 15 fails induced 2C_2-free
    l3 = [x for x in range(1, 63) if x.bit_count() == 3]
    bad6 = [1, 3] + l3 + [31, 62]
    assert not is_induced_2c2_free(bad6)
    # Claimed bad weight 16/10 on n = 5 impossible for [1,10,1,1] + one more 2-subset? All 10 already included!
    # Adding {1,2,3} = 14 to witness5 creates induced 2C_2
    bad5 = [1, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 7, 15, 14]
    assert lubell(5, bad5) == Fraction(16, 10)
    assert not is_induced_2c2_free(bad5)
    return {"bad4_rejected": True, "bad5_rejected": True, "bad6_rejected": True}


def main():
    if not __debug__:
        raise SystemExit("Python assertions must be enabled")
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 -I -B verify_m2_lubell.py")
    out = {
        "n4": check_n4(),
        "n5": check_n5(),
        "n6_witness": check_n6_witness(),
        "r1_kill": check_r1_kill(),
        "r2_small_pairs": check_r2_small_pairs(),
        "s_star_coupling": check_s_star_coupling(),
        "ramsey_sum": check_ramsey_sum(),
        "negative_controls": check_negative_controls(),
    }
    print(json.dumps(out, indent=2))
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
