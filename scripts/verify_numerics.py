"""Verify the 60 fixed high-cell inputs and optionally replay their exact arithmetic.

Table mode checks the four original receipts against the frozen Lean tables and
certificates/cells.tsv. --full also recomputes the rational bounds, independent
fan, fixed-point tree, integer duals, and facet certificates. This numerical
verification is outside the Lean kernel; HighIntegrals remains an explicit
premise of the main theorem.
"""
import argparse
import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import re
import sys
import time

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "numerics"
DATA = SRC / "results"
FORMAL = ROOT / "src"
CELLS = ROOT / "certificates" / "cells.tsv"
sys.path.insert(0, str(SRC))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(key):
    return json.loads((DATA / ("target168_" + key + ".json")).read_bytes())


def lean_list(module, name):
    text = (FORMAL / ("Target168" + module + ".lean")).read_text(encoding="utf-8")
    match = re.search(r"^def " + name + r" [^\n]+:=\s*(\[.*?\])\s*\n(?=\S)", text, re.M | re.S)
    if not match:
        raise ValueError(f"Missing literal table {module}.{name}")
    return ast.literal_eval(match.group(1))


def check_hashes(sources):
    for name, expected in sources.items():
        path = (SRC / name) if not name.endswith(".json") or "/" in name else (DATA / name)
        assert digest(path) == expected, f"Receipt fingerprint differs for {name}"


def check_table():
    raw = read("rough_high_6")
    fan = read("gateaudit_high_6")
    tree = read("gateaudit_high_tree")
    closed = read("gateaudit_high_closed")
    check_hashes(raw["source"])
    check_hashes(fan["sha256"])
    check_hashes(closed["sha256"])
    assert tree["sha256"] == digest(DATA / "target168_rough_high_6.json")
    assert raw["depth"] == fan["depth"] == 6 and raw["s"] == 208000
    assert Fraction(raw["gamma"]) == Fraction(1, 250)
    assert tree["scale"] == 10**18 and tree["count"] == 1211
    rates = lean_list("GateAuditReceipt", "rates")
    grid = lean_list("RoughSchedule", "grid")
    high = lean_list("RoughLabel", "high")
    assert len(rates) == len(grid) == 18 and all(len(row) == 10 for row in rates)
    assert len(high) == len(raw["rows"]) == len(fan["rows"]) == len(tree["rows"]) == len(closed["report"]) == 12
    rows = ["k\tj\tN\tdim\tT_1e6\ta_1e6\tu_1e6\tI_1e6\trate_1e14\tparents\tchambers\trejected\tjson_row_0based\tjson_piece_0based"]
    cells, zeros = set(), set()
    counts = [0, 0, 0]
    for k in range(6, 18):
        idx = k - 6
        rec, ref = raw["rows"][idx], fan["rows"][idx]
        fix, geom = tree["rows"][idx], closed["report"][idx]
        t, a, u, i = grid[k][:4]
        assert fix["k"] == k and t == rec["T"] == ref["T"] == geom["T"] == fix["T"]
        assert [a, u, i, high[idx]] == [rec["a"], rec["u"], rec["I"], rec["weight"]]
        assert rec["R"] == ref["R"] and rec["b_upper_1e8"] == ref["b_upper_1e8"]
        parts = (rec["pieces"], ref["byk"], fix["pieces"], geom["rows"])
        nmax = min(9, 10**6 // (10**6 - 2*a))
        assert all([p["k"] for p in group] == list(range(2, nmax+1)) for group in parts)
        for j, (p, v, f, g) in enumerate(zip(*parts)):
            n = j + 2
            cost = rates[k][j]
            assert cost == p["cost_1e14"] == v["fee"] == f["units"] and f["lost_units"] == 0
            assert Fraction(p["volume"]) == Fraction(v["vol"])
            assert p["simplices"] == v["simplices"] == f["simplices"] == g["simplices"]
            assert v["chambers"] == g["used"]
            assert n * p["simplices"] == g["wall"] + 2*g["pairs"]
            if n == 2:
                continue
            cells.add((k, j))
            if cost == 0:
                zeros.add((k, n))
                assert g["used"] == p["simplices"] == 0
            line = [k, j, n, j+1, t, a, u, i, cost, p["simplices"], g["used"], g["rejected"], idx, j]
            rows.append("\t".join(map(str, line)))
            for b, val in enumerate(line[9:12]):
                counts[b] += val
    expected = {(k, j) for k in range(6, 18) for j in range(1, 8)
                if not ((j == 5 and k < 11) or (j == 6 and k < 15) or (j == 7 and k < 16))}
    assert len(cells) == 60 and cells == expected and counts == [1166, 344, 1993]
    assert zeros == {(k, 6) for k in range(6, 11)} | {(15, 8)}
    table = ("\n".join(rows) + "\n").encode()
    assert CELLS.read_bytes() == table, "cells.tsv no longer matches the four original receipts"
    print("Verified 72 high entries. External list: 60 cells, 54 nonzero, 6 zero.")
    print("1166 parents, 344 chambers, 1993 rejected branches. SHA256 cells.tsv", digest(CELLS), flush=True)
    return raw, fan, tree, closed


def replay(raw, fan, tree, closed):
    import target168_rough_high as high
    import target168_gateaudit_high as second
    import target168_gateaudit_high_closed as glue
    import target168_gateaudit_high_tree as fixed
    assert len(high.ROWS) == 12
    assert high.S == raw["s"] and high.G == Fraction(raw["gamma"])
    for idx, row in enumerate(high.ROWS):
        got = high.bound(row, 6)
        got["weight"] = list(got["weight"])
        assert got == raw["rows"][idx], f"Raw cost differs in row {idx+6}"
        assert second.independent(row, 6, got) == fan["rows"][idx], f"Fan differs in row {idx+6}"
        print("Rational upper bound and independent fan passed for k =", idx+6, flush=True)
    assert glue.verify(False) == closed
    print("Closed facets and excluded-branch duals passed.", flush=True)
    result = fixed.verify(10**18)
    for obj in (result, tree):
        for row in obj["rows"]:
            for piece in row["pieces"]:
                piece.pop("error")
    assert result == tree
    print("Fixed point tree passed at scale 10^18. All 1211 simplex prices verified.", flush=True)


if __name__ == "__main__":
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="Recompute all exact-arithmetic certificates")
    args = parser.parse_args()
    payload = check_table()
    if args.full:
        replay(*payload)
    print("Mode", "full" if args.full else "table", "elapsed seconds", round(time.monotonic() - start, 2))
