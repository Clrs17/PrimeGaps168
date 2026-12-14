from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import factorial, lcm, prod
from pathlib import Path
import argparse
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
PKG = ROOT
RESEARCH = ROOT / "numerics"
sys.path.insert(0, str(RESEARCH))
import target168_rough_high as high
import target168_gateaudit_high_tree as high_tree
from target168_gateaudit_low_tree import children, ceil

SCALE = 10**18
EXPECTED_FAMILIES = {3: 1, 4: 2, 5: 4, 6: 4, 7: 3, 8: 1, 9: 1}
INPUTS = [
    "target168_rough_high.py", "target168_rough_chamber.py",
    "target168_gateaudit_low_tree.py", "target168_wide_classes.py",
    "results/target168_rough_high_6.json",
    "results/target168_gateaudit_high_tree.json",
    "results/target168_wide_classes.json",
]


def det_signed(rows):
    m = [list(r) for r in rows]
    n = len(m)
    sign = 1
    previous = 1
    for i in range(n - 1):
        pivot = next(j for j in range(i, n) if m[j][i])
        if pivot != i:
            m[i], m[pivot] = m[pivot], m[i]
            sign = -sign
        for s in range(i + 1, n):
            for u in range(i + 1, n):
                m[s][u] = (m[s][u] * m[i][i] - m[s][i] * m[i][u]) // previous
        previous = m[i][i]
    return sign * m[-1][-1]


def moment(pts, d):
    n = len(pts)
    b = 26 * d
    vv = [b - sum(max(b - 125 * u, 0) for u in z) for z, _ in pts]
    strong = min(vv) > 0 and b * b <= 249 * min(vv) ** 2
    if not strong:
        vv = [0] * n
    ww = []
    for (z, _), r in zip(pts, vv):
        assert min(z) > 0 and sum(z) == d
        if strong:
            numerator = SCALE * 250 * d**n * b * b
            denominator = prod(z) * (b * b + 249 * r * r)
        else:
            numerator = SCALE * 250 * d**n
            denominator = prod(z)
        ww.append(numerator // denominator + 1)
    aa = [a for _, a in pts]
    h = sum(aa)
    value = ((h * h + sum(x * x for x in aa)) * sum(ww) +
             2 * h * sum(x * w for x, w in zip(aa, ww)) +
             2 * sum(x * x * w for x, w in zip(aa, ww)))
    return value, strong


def evaluate_tree(start, d, depth):
    stats = {"leaves": 0, "strong": 0, "flat": 0}

    def go(pts, current_d, remaining):
        if remaining == 0:
            value, strong = moment(pts, current_d)
            stats["leaves"] += 1
            stats["strong" if strong else "flat"] += 1
            return value, ("leaf",)
        i, j = max(combinations(range(len(pts)), 2), key=lambda pr: sum(
            (x - y) ** 2 for x, y in zip(pts[pr[0]][0], pts[pr[1]][0])))
        left_c, left = go(children(pts, i, j)[0], 2 * current_d, remaining - 1)
        right_c, right = go(children(pts, i, j)[1], 2 * current_d, remaining - 1)
        return left_c + right_c, (i, j, left, right)

    c, plan = go(start, d, depth)
    return c, plan, stats


def plan_cuts(plan):
    if plan[0] == "leaf":
        return []
    i, j, left, right = plan
    return [[i, j]] + plan_cuts(left) + plan_cuts(right)


def plan_lean(plan):
    if plan[0] == "leaf":
        return ".leaf"
    i, j, left, right = plan
    return f"(.node {i} {j} {plan_lean(left)} {plan_lean(right)})"


def vector(row):
    return "![" + ",".join(str(x) for x in row) + "]"


def rows_lean(rows):
    return "![" + ",".join(vector(r) for r in rows) + "]"


def sum_lean(terms):
    return "(" + "+".join(terms) + ")" if len(terms) > 1 else terms[0]


def sum_proof(terms):
    if len(terms) == 1:
        return terms[0]
    return f"add_le_add ({sum_proof(terms[:-1])}) ({terms[-1]})"


def source_hashes():
    return {name: sha256((RESEARCH / name).read_bytes()).hexdigest() for name in INPUTS}


def make_parent(row_number, n, local_index, chamber_index, small, rank, z, row):
    q, _, r = rank if len(rank) == 3 else (*rank, 0)
    leaves = list(high.leaves(n))
    assert len(leaves) == EXPECTED_FAMILIES[n]
    matches = [(i, sm, mx) for i, (_, sm, mx) in enumerate(leaves) if list(sm) == list(small)]
    assert len(matches) == 1, (row_number, n, chamber_index, small, matches)
    family_index, expected_small, maximal = matches[0]
    assert family_index == chamber_index, (
        row_number, n, chamber_index, family_index, small, expected_small, maximal)
    word = sum(1 << m for m in small)
    d = lcm(*(map(sum, z)))
    points = [tuple(Q(v, sum(x)) for v in x) for x in z]
    zz = [tuple(int(v * d) for v in point) for point in points]
    assert all(sum(x) == d for x in zz)
    e = 6000000000 * d
    value = high.evaluate(row, small, rank, n)
    av, _ = zip(*(value(point) for point in points))
    aa = [int(a * e) for a in av]
    assert all(Q(a, e) == a0 for a, a0 in zip(aa, av))
    depth = max(0, 8 - n)
    c, plan, stats = evaluate_tree(list(zip(zz, aa)), d, depth)
    det = det_signed(zz)
    assert abs(det) == high.determinant(zz)
    denom = 2**depth * (2**depth * e)**2 * SCALE * n * (n + 1) * (n + 2)
    cap = Q(abs(det) * c, d**n * factorial(n - 1) * denom)
    units = ceil(cap * 10**14)
    original, replayed, _ = high_tree.leaf_eval(row, n, small, rank, z, SCALE)
    assert replayed == units
    name = f"k{row_number:02d}_n{n:02d}_{local_index:03d}"
    return {
        "name": name, "row": row_number, "N": n, "local_index": local_index,
        "chamber_index": chamber_index, "family": f"parents{n}_{chamber_index}",
        "small": list(small), "maximal": list(maximal), "T": word,
        "q": q, "r": r, "rank": list(rank), "original_z": z,
        "d": d, "Z": zz, "e": e, "A": aa, "depth": depth,
        "cuts": plan_cuts(plan), "c": c, "treeDenom": denom,
        "det": det, "abs_det": abs(det), "units": units,
        "original_units": original, "cap": str(cap), **stats,
    }, plan


def hdet(p):
    z, d, det, n = f"z_{p['name']}", p["d"], p["det"], p["N"]
    return f"(fullMatrix (scaleRows {d} {z})).det = ({det}:ℤ) / ({d}^{n}:ℤ)"


def parent_lean(p):
    name, n, row = p["name"], p["N"], p["row"]
    z = f"z_{name}"
    a = f"a_{name}"
    plan = f"plan_{name}"
    d, e, c, units = p["d"], p["e"], p["c"], p["units"]
    q, r, word = p["q"], p["r"], p["T"]
    height = f"fun i => ExtD.bitHeight {row} {word} {q} {r} {d} ({z} i)"
    den = f"treeDenom {n} {p['depth']} (10^18) {e}"
    price_exact = (f"parent_price (n := {n-1}) (depth := {p['depth']}) (P := (10^18 : ℤ)) "
                   f"(d := {d}) (e := {e}) (c := {c}) (detZ := {p['det']}) (Z := {z}) (units := {units})")
    if units == 1:
        price_tactic = (f"simpa only [Int.cast_ofNat, Nat.cast_one] using\n"
                        f"    ({price_exact} (by decide) (by decide) (by decide) normalized_{name} hdet (by decide +kernel))")
    else:
        price_tactic = f"exact parent_price (by decide) (by decide) (by decide) normalized_{name} hdet (by decide +kernel)"
    out = [
        f"def {z} : intRows {n} := {rows_lean(p['Z'])}",
        f"def {a} : digs {n} := {vector(p['A'])}",
        f"def {plan} : MidPlan {n} {p['depth']} := {plan_lean(p['_plan'])}",
        f"theorem rows_{name} : ∀ i, ∑ j, {z} i j = {d} := by\n  decide +kernel",
        f"theorem normalized_{name} : normalized (scaleRows {d} {z}) :=\n"
        f"  normalized_of_rows (by decide) rows_{name}",
        f"set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 16384 in\n"
        f"theorem height_{name} : {a} = {height} := by\n  decide +kernel",
        f"set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 16384 in\n"
        f"theorem evaluate_{name} : wideNumer (10^18) {plan} {d} {z} {a} = some {c} := by\n"
        "  decide +kernel",
        f"theorem chopped_{name} : Chopped (scaleRows {d} {z}) "
        f"(scaleVec {e} ({height})) (({c}:ℝ) / {den}) := by\n"
        f"  rw [←height_{name}]\n  exact run_wide (by decide) (by decide) evaluate_{name}",
        f"theorem price_{name} (hdet : {hdet(p)}) :\n"
        f"    jac (scaleRows {d} {z}) * (normVol {n-1} * (({c}:ℝ) / {den})) ≤\n"
        f"      ({units}:ℝ) / 10^14 := by\n"
        f"  {price_tactic}",
    ]
    family = f"ExtD.parents{n}_{p['chamber_index']}"
    room = f"D_{name}"
    geom = (f"∀ x ∈ {room}, densityKK {row} x ≠ 0 → ExtD.holds {row} (finish x) {family} ∧ "
            f"ExtD.rankAt (zeta {row}) (finish x) {q} ∧ readsCut {row} (finish x) (ExtD.rankFlag {n} {r})")
    out.append(
        f"theorem sheet_{name} (hf : FiniteKK {row} {n-1}) "
        f"{{{room} : Set (cube {n-1})}} (hmeas : MeasurableSet {room})\n"
        f"    (hasc : {room} ⊆ ascending {n-1}) (hgeom : {geom})\n"
        f"    (hdet : {hdet(p)}) :\n"
        f"    sheet {row} (shell (scaleRows {d} {z}) ∩ {room}) ≤ ({units}:ℝ) / 10^14 := by\n"
        f"  have heval : wideNumer (10^18) {plan} {d} {z} ({height}) = some {c} := by\n"
        f"    rw [←height_{name}]\n    exact evaluate_{name}\n"
        f"  have htracks : tracks {row} {room} (scaleRows {d} {z}) (scaleVec {e} ({height})) := by\n"
        f"    exact ExtD.family{n}_tracks (k := {row}) (T := {word}) (q := {q}) (r := {r})\n"
        f"      (P := {family}) (d := {d}) (Z := {z}) (D := {room})\n"
        f"      (by decide) (by decide) (by decide) ExtD.parents{n}_{p['chamber_index']}_link\n"
        f"      (by decide) normalized_{name} hasc hgeom\n"
        f"  have hp := price_wide (k := {row}) (P := (10^18 : ℤ)) (d := {d}) (e := {e})\n"
        f"    (c := {c}) (A := {height}) (Z := {z}) (D := {room}) (t := {plan})\n"
        f"    (by decide) hf hmeas (by decide) (by decide) heval normalized_{name} htracks\n"
        f"  exact hp.trans (price_{name} hdet)"
    )
    prints = ["rows", "normalized", "height", "evaluate", "chopped", "price", "sheet"]
    out.extend(f"#print axioms {kind}_{name}" for kind in prints)
    p.update({"z": z, "a": a, "plan_name": plan, "height_expr": height,
              "den_expr": den, "room": room, "geom_expr": geom})
    return "\n\n".join(out)


def group_lean(group):
    k, n = group["row"], group["N"]
    ps = group["parents"]
    body = "\n\n".join(parent_lean(p) for p in ps)
    units = [str(p["units"]) for p in ps]
    unit_sum = sum_lean(units)
    price_terms = [
        f"jac (scaleRows {p['d']} {p['z']}) * (normVol {n-1} * (({p['c']}:ℝ) / {p['den_expr']}))"
        for p in ps
    ]
    binders = "\n".join(f"    (hdet_{p['name']} : {hdet(p)})" for p in ps)
    proofs = [f"price_{p['name']} hdet_{p['name']}" for p in ps]
    price_sum = sum_lean(price_terms)
    group = f"k{k:02d}_n{n:02d}"
    if len(ps) == 1:
        final_step = f"by rw [←units_{group}]; simp only [Nat.cast_one]" if ps[0]["units"] == 1 else f"by rw [←units_{group}]; simp only [Nat.cast_ofNat]"
    else:
        one_cast = "Nat.cast_one, " if any(p["units"] == 1 for p in ps) else ""
        final_step = f"by rw [←units_{group}]; simp only [{one_cast}Nat.cast_add, Nat.cast_ofNat, add_div]"
    out = [body,
           f"set_option maxRecDepth 16384 in\ntheorem units_{group} : {unit_sum} = rate {k} {n-2} := by\n  decide +kernel",
           f"set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 16384 in\ntheorem price_group_{group}\n{binders} :\n"
           f"    {price_sum} ≤ (rate {k} {n-2}:ℝ) / 10^14 := by\n"
           f"  calc\n    _ ≤ {sum_lean([f'({u}:ℝ) / 10^14' for u in units])} := {sum_proof(proofs)}\n"
           f"    _ = _ := {final_step}",
           f"#print axioms units_{group}", f"#print axioms price_group_{group}"]
    sheet_terms = [f"sheet {k} (shell (scaleRows {p['d']} {p['z']}) ∩ D_{p['name']})" for p in ps]
    sheet_binders = [f"    (hf : FiniteKK {k} {n-1})"]
    for p in ps:
        sheet_binders.extend([
            f"    {{D_{p['name']} : Set (cube {n-1})}}",
            f"    (hmeas_{p['name']} : MeasurableSet D_{p['name']})",
            f"    (hasc_{p['name']} : D_{p['name']} ⊆ ascending {n-1})",
            f"    (hgeom_{p['name']} : {p['geom_expr']})",
            f"    (hdet_{p['name']} : {hdet(p)})",
        ])
    sheet_proofs = [
        f"sheet_{p['name']} hf hmeas_{p['name']} hasc_{p['name']} hgeom_{p['name']} hdet_{p['name']}"
        for p in ps
    ]
    out.extend([
        f"set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 16384 in\ntheorem sheet_group_{group}\n" + "\n".join(sheet_binders) + " :\n"
        f"    {sum_lean(sheet_terms)} ≤ (rate {k} {n-2}:ℝ) / 10^14 := by\n"
        f"  calc\n    _ ≤ {sum_lean([f'({u}:ℝ) / 10^14' for u in units])} := {sum_proof(sheet_proofs)}\n"
        f"    _ = _ := {final_step}",
        f"#print axioms sheet_group_{group}",
    ])
    return "\n\n".join(out)


def collect(selected):
    src6 = json.loads((RESEARCH / "results/target168_rough_high_6.json").read_bytes())
    srct = json.loads((RESEARCH / "results/target168_gateaudit_high_tree.json").read_bytes())
    before = source_hashes()
    groups = []
    zero_groups = []
    covered = set()
    for row_number, (row, rec6, rect) in enumerate(zip(high.ROWS, src6["rows"], srct["rows"]), 6):
        _, a, _, _, _, _, _, _, r, *_ = row
        labels = [10**6 - a - row[3] - 20, high.S] + ([10**6 - 2*a + row[2]] if r else [])
        assert rec6["T"] == rect["T"] == row[0]
        for piece6, piecet in zip(rec6["pieces"], rect["pieces"]):
            n = piece6["k"]
            assert n == piecet["k"]
            if n < 3:
                continue
            records = list(high.pieces(n, a, labels))
            assert len(records) == piece6["simplices"] == piecet["simplices"]
            key = (row_number, n)
            covered.add(key)
            if not records:
                zero_groups.append({"row": row_number, "N": n})
                continue
            if selected and key not in selected:
                continue
            parents, plans = [], []
            for local_index, (chamber_index, small, rank, z) in enumerate(records):
                p, plan = make_parent(row_number, n, local_index, chamber_index, small, rank, z, row)
                parents.append(p)
                plans.append(plan)
            assert sum(p["original_units"] for p in parents) == piece6["cost_1e14"]
            assert sum(p["units"] for p in parents) == piecet["units"]
            groups.append({"row": row_number, "N": n, "depth": max(0, 8-n),
                           "parents": parents, "units": piecet["units"],
                           "original_units": piece6["cost_1e14"], "leaves": sum(p["leaves"] for p in parents),
                           "strong": sum(p["strong"] for p in parents), "flat": sum(p["flat"] for p in parents)})
            for p, plan in zip(parents, plans):
                p["_plan"] = plan
    assert source_hashes() == before
    all_keys = {(k, n) for k in range(6, 18) for n in range(3, 10)}
    missing_groups = [{"row": k, "N": n} for k, n in sorted(all_keys - covered)]
    return groups, zero_groups, missing_groups, before


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--only", help="comma-separated row:N pairs")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    selected = None
    if args.only:
        selected = {tuple(map(int, x.split(":"))) for x in args.only.split(",")}
    groups, zero_groups, missing_groups, hashes = collect(selected)
    (PKG / "numerics/parent_data").mkdir(parents=True, exist_ok=True)
    (PKG / "src").mkdir(parents=True, exist_ok=True)
    for group in groups:
        k, n = group["row"], group["N"]
        name = f"K{k:02d}N{n:02d}"
        text = ("import Target168ExtMCore\n\n"
                "/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; "
                "generated privately from target168_gateaudit_high_tree.py. -/\n"
                "open MeasureTheory Filter Metric\nopen scoped Classical Topology NNReal ENNReal\n"
                "namespace PrimeGap37.ExtM\nnoncomputable section\n"
                "open PrimeGap37.GateAuditSpectrum\nopen Finset\nopen RoughLabel (zeta)\n\n"
                + group_lean(group) + "\n\nend\nend PrimeGap37.ExtM\n")
        assert not re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M)
        path = PKG / f"src/Target168ExtM{name}.lean"
        if args.check:
            assert path.read_text(encoding="utf8") == text, path
        else:
            path.write_text(text, encoding="utf8", newline="\n")
        serializable = {k2: v for k2, v in group.items() if k2 != "parents"}
        serializable["parents"] = [{k2: v for k2, v in p.items() if not k2.startswith("_") and
                                    k2 not in {"z", "a", "plan_name", "height_expr", "den_expr", "room", "geom_expr"}}
                                   for p in group["parents"]]
        data_path = PKG / f"numerics/parent_data/{name}.json"
        data_text = json.dumps(serializable, indent=1) + "\n"
        if args.check:
            assert data_path.read_text(encoding="utf8") == data_text, data_path
        else:
            data_path.write_text(data_text, encoding="utf8")
        print(name, len(group["parents"]), group["leaves"], group["units"], flush=True)
    manifest = {"groups": [{k: v for k, v in g.items() if k != "parents"} |
                           {"parent_names": [p["name"] for p in g["parents"]]} for g in groups],
                "zero_groups_seen": zero_groups, "missing_groups": missing_groups,
                "source_sha256": hashes}
    path = PKG / "numerics/parent_data/manifest.json"
    if not args.check:
        path.write_text(json.dumps(manifest, indent=1) + "\n", encoding="utf8")
    print("TOTAL", sum(len(g["parents"]) for g in groups), sum(g["leaves"] for g in groups))


if __name__ == "__main__":
    main()
