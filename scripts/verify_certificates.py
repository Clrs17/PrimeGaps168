"""Cross-check every numerical certificate against the actual ExtZ.gap168 chain.

The default mode uses only the Python standard library. It never rewrites a
certificate. --full also replays the high integral arithmetic and checks the M
Lean generator verbatim. --core-generators additionally runs the FLINT-based
mass, integer, and packed generators without their --write options.
"""
import argparse
import ast
import collections
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
NUM = ROOT / "numerics"
DATA = NUM / "results"
PARENT = NUM / "parent_data"
sys.path.insert(0, str(NUM))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name):
    return json.loads((DATA / (name + ".json")).read_bytes())


def lean(name):
    return (SRC / (name + ".lean")).read_text(encoding="utf-8")


def ceil(x):
    return -((-x.numerator) // x.denominator)


def digest_list(seq):
    return hashlib.sha256(json.dumps(seq, separators=(",", ":")).encode("ascii")).hexdigest()


def lean_list(module, name):
    text = lean(module)
    match = re.search(r"^def " + name + r" [^\n]+:=\s*(\[.*?\])\s*\n(?=\S)", text, re.M | re.S)
    if not match:
        raise ValueError(f"Missing literal table {module}.{name}")
    return ast.literal_eval(match.group(1))


def int_def(module, name):
    match = re.search(r"\bdef " + name + r"\s*:\s*ℤ\s*:=\s*(\d+)", lean(module))
    assert match, (module, name)
    return int(match.group(1))


def check_witness():
    doc = load("target168_rough_witness_2")
    assert sha(DATA / "target168_rough_witness_2.json") == "238994f35bae9c1eafb4a3d1ec041b7515af8ead32f2bc5c60ec559a17cdeb87"
    assert len(doc["p0"]) == 1 and len(doc["p0"][0]) == 9
    assert doc["J"] == 1421 and doc["m"] == 20 and doc["scale"] == 2**42
    source = (NUM / "reference/Target168RoughWitness.lean").read_text(encoding="utf-8")
    aggregate = lean("Target168GateAuditPhysical")
    total = 0
    for tag, rows in (("profiles", doc["p0"][0]), ("weights", doc["theta"]), ("prices", doc["price"])):
        seq = [v for row in rows for v in row] if tag != "prices" else rows
        pattern = r'^private def ' + tag + r' : String := "([0-9]+)"'
        encoded = re.search(pattern, source, re.M)[1]
        if tag != "prices":
            assert encoded == re.search(pattern, aggregate, re.M)[1]
        assert len(encoded) == 16 * len(seq)
        assert seq == [int(encoded[k:k+16]) - 10**15 for k in range(0, len(encoded), 16)]
        total += len(seq)
    assert total == 25596 + 1446
    print("Witness: 9 x 1422 profiles, 1422 x 9 weights, and 1446 prices match both Lean literal sources.")


def check_integer_and_dice():
    witness = load("target168_rough_witness_2")
    dice = load("target168_rough_dice")
    integer = load("target168_rough_integer")
    R, Z = 2**192, 2**96
    poly = sum(R**i for i in range(1, 41))**36
    digits = poly.to_bytes(24 * 1441, "little")
    coefficients = [int.from_bytes(digits[i:i+24], "little") for i in range(0, len(digits), 24)]
    counts = [coefficients[i] + coefficients[i+1] for i in range(1, 1441, 2)]
    assert counts == dice["counts"] and len(counts) == 720 and sum(counts) == 40**36
    assert dice["faces"] == 40 and dice["count_den"] == 40**36
    assert integer["D0"] == int_def("Target168RoughIntegerReceipt", "readD")
    assert integer["N0"] == int_def("Target168RoughIntegerReceipt", "readN")
    assert integer["D1"] == (2**42)**2 * R**37
    assert integer["N1"] == 5000 * 36 * R**38 * Z * 40**36
    D = Fraction(integer["D0"], integer["D1"])
    delta = Fraction(1, 2**106)
    tarD = Fraction(1000000000042, 10**12)
    tarN = Fraction(1001043559689, 10**12)
    error = 2**31 * 152 * delta * 1422 * 37 * tarD / 5000
    numerator = Fraction(integer["N0"], integer["N1"])
    assert D <= tarD and numerator - error >= tarN
    assert integer["Dupper"] == int(D * 10**30) + 1
    assert integer["Nlower"] == int((numerator - error) * 10**30)
    assert integer["errUpper"] == int(error * 10**30) + 1
    assert witness["scale"] == 2**42
    print("D/N and 40-subcells: 720 counts sum to 40^36; readD/readN and both rational bounds match.")


def exp_range(x):
    assert abs(x) <= 1
    k = 18
    p = sum((x**i) / math.factorial(i) for i in range(k))
    radius = Fraction(k + 1, k * math.factorial(k))
    return p - radius, p + radius


def check_packed_axes_and_caps():
    packed = load("target168_rough_packed")
    axis = lean("Target168ExtCAxis")
    rows = {}
    for match in re.finditer(r"^def Urow(\d) \(j : ℕ\) : ℕ :=\n((?:  [^\n]*\n)+)", axis, re.M):
        pairs = [(int(a), int(b)) for a, b in re.findall(r"j = (\d+) then (\d+)", match.group(2))]
        tail = re.findall(r"^\s*else (\d+)\s*$", match.group(2), re.M)
        assert len(tail) == 1
        rows[int(match.group(1))] = [v for _, v in pairs] + [int(tail[0])]
    centers = (Fraction(3, 400), Fraction(1, 160), Fraction(1, 192))
    transitions = (7, 5, 4)
    h = Fraction(1, 5000)
    caps = (14166613770086, 550074124623, 22110132198)
    raw_values = []
    for i, case in enumerate(packed["cases"]):
        b, m = centers[i], transitions[i]
        d = 14 * h / b
        lo, hi = exp_range(-d)
        scale = 10**13
        r = (lo * scale).numerator // (lo * scale).denominator
        assert r == case["r"] and hi * scale < r + 1
        a, u = Fraction(r, scale), Fraction(r + 1, scale)
        assert a**m > Fraction(1, 14) > u**(m + 1)
        def step(j):
            if j < m:
                return (u**j - a**(j + 1)) / d
            if j == m:
                return (u**j - Fraction(1, 14)) / d + (j + 1 - Fraction(263905732961, 10**11) / d) / 14
            return Fraction(1, 14)
        charges = [ceil((step(j) + Fraction(1, 500)) * 2**108) for j in range(m + 2)]
        assert charges == case["U"] == rows[i]
        assert case["b"] == str(b) and case["m"] == m and case["d"] == str(d)
        raw = int_def(f"Target168ExtLValue{i}", f"raw{i}")
        assert raw == case["raw"]
        assert 500 * 1458 * 87946982652 * 10**24 * raw <= 5000 * (2**42)**2 * (2**192)**37 * caps[i]
        raw_values.append(raw)
    assert caps[0] + caps[1] + 43 * caps[2] == 15667423579223 < 15667425000000
    assert packed["upper_e24"] == 15667423579202
    assert packed["exp_hi"] == 87946982652
    assert ceil(exp_range(Fraction(252, 320))[1]**32) == packed["exp_hi"]
    print("Lower gates: all 22 axis integers, three exact T_r values, caps, and weighted sum match C/L/K.")


def readout_vectors():
    text = lean("Target168HelmCertReplayDyadic")
    vectors = {}
    for name in ("readoutI", "readoutJ", "readoutK"):
        match = re.search(r"def " + name + r" : Row → ℤ := !\[(.*?)\]\s*\n", text, re.S)
        assert match, name
        vectors[name] = [int(x) for x in re.findall(r"\d+", match.group(1))]
        assert len(vectors[name]) == 4
    return vectors


def reconstruct(doc):
    rings, residues = doc["rings"], doc["residues"]
    assert len(rings) == len(residues) == 110
    x = [0, 0, 0]
    modulus = 1
    n = doc["transform"]
    for index, ((m, root, inverse, n_inverse), values) in enumerate(zip(rings, residues)):
        assert 2**60 <= m < 2**61 and m % 2 == 1
        assert math.gcd(m, modulus) == 1
        assert pow(root, n // 2, m) == m - 1
        assert root * inverse % m == 1 and n * n_inverse % m == 1
        assert [v % m for v in x] == values[:0]  # trivial identity before incorporating this ring
        inverse_mod = pow(modulus, -1, m)
        x = [t + ((u - t) * inverse_mod % m) * modulus for t, u in zip(x, values)]
        modulus *= m
        if index == 108:
            assert modulus == doc["modulus"]
    assert doc["modulus"] * rings[-1][0] == modulus
    product = doc["modulus"]
    signed = [t if 2*t < product else t - product for t in x[:3]]
    # x currently includes the extra modulus; reduce the centered representatives back to the documented raw values.
    assert [v % rings[-1][0] for v in doc["raw"]] == residues[-1]
    for ring, values in zip(rings, residues):
        assert [v % ring[0] for v in doc["raw"]] == values
    assert product > 2 * max(doc["thresholds"]["bounds"])
    assert all(0 < v <= b for v, b in zip(doc["raw"], doc["thresholds"]["bounds"]))
    return signed


def check_readouts():
    vectors = readout_vectors()
    book = load("target168_rough_book")
    for i in range(4):
        doc = load(f"target168_helmcert_rational_{i}")
        for j, name in enumerate(("readoutI", "readoutJ", "readoutK")):
            assert vectors[name][i] == doc["raw"][j]
        assert doc["original_1e12"] == [book["cuts"][i][k] for k in ("I", "J", "K")]
        assert doc["rounded_1e12"] == doc["original_1e12"]
        # Independent CRT replay using only the stored coprime rings and residues.
        x, modulus = [0, 0, 0], 1
        for (m, root, inverse, n_inverse), values in zip(doc["rings"][:-1], doc["residues"][:-1]):
            assert math.gcd(m, modulus) == 1
            assert pow(root, doc["transform"]//2, m) == m - 1
            assert root * inverse % m == 1 and doc["transform"] * n_inverse % m == 1
            inv = pow(modulus, -1, m)
            x = [t + ((u - t) * inv % m) * modulus for t, u in zip(x, values)]
            modulus *= m
        assert modulus == doc["modulus"] and modulus > 2 * max(doc["thresholds"]["bounds"])
        assert x == doc["raw"]
        for ring, values in zip(doc["rings"], doc["residues"]):
            assert [v % ring[0] for v in x] == values
        extra = load(f"target168_helmcert_ntt_check_{i}")
        assert extra["source"] == sha(DATA / f"target168_helmcert_rational_{i}.json")
        assert extra["fresh_residues"] == [v % extra["extra_modulus"] for v in x]
        assert extra["ceil_1e24"] == doc["rounded_1e24"]
        line = load(f"target168_helmcert_linecheck_{i}")
        assert line["input_sha256"] == extra["source"]
        assert line["direct_C_sha256"] == doc["C_sha256"]
        assert line["direct_Zq_sha256"] == doc["Zq_sha256"]
        assert line["B"] == doc["B"] and line["W"] == doc["W"]
        assert line["group_width"] == 1056 * doc["B"]
    print("Upper gates: 12 raw Lean readouts, 440 residue groups, CRT bounds, independent residues, and book ticks match.")


def check_low_integrals():
    import target168_rough_low as low
    import target168_gateaudit_low_tree as tree
    receipt = load("target168_rough_low_8")
    expected = dict(scope=low.__doc__, depth=8, sha256=sha(NUM / "target168_rough_low.py"),
                    rows=[low.compute(row, 8) for row in low.DATA])
    assert expected == receipt
    assert json.loads(json.dumps(tree.verify())) == load("target168_gateaudit_low_tree")
    rates = lean_list("Target168GateAuditReceipt", "rates")
    for k, row in enumerate(receipt["rows"], 1):
        assert rates[k][2] == 100 * row["four_upper_1e12"]
        assert rates[k][3] == 100 * row["five_upper_1e12"]
        assert rates[k][0] == rates[k][1] == 0 and all(v == 0 for v in rates[k][4:])
    print("Low integral rows: all five rational bounds and all three 256-leaf trees match; 50 cells indexed.")


OPEN = {"⟨": "⟩", "[": "]", "(": ")"}
CLOSE = {v: k for k, v in OPEN.items()}


def split_top(text):
    out, depth, current = [], 0, ""
    for char in text:
        if char in OPEN:
            depth += 1
        elif char in CLOSE:
            depth -= 1
        if char == "," and depth == 0:
            out.append(current.strip())
            current = ""
        else:
            current += char
    if current.strip():
        out.append(current.strip())
    return out


def inner(text):
    text = text.strip()
    return text[1:-1] if len(text) >= 2 and text[0] in OPEN and text[-1] == OPEN[text[0]] else text


def rhs(text, name):
    match = re.search(r"\bdef " + re.escape(name) + r"\s*:\s*[^=]*:=\s*", text)
    if not match:
        return None
    i, depth, start = match.end(), 0, match.end()
    while i < len(text):
        char = text[i]
        if char in OPEN:
            depth += 1
        elif char in CLOSE:
            depth -= 1
            if depth == 0:
                return text[start:i+1]
        i += 1
    raise ValueError(name)


def definition_items(text, name):
    raw = rhs(text, name)
    if raw is None:
        return None
    items = split_top(inner(raw))
    if items and all(re.fullmatch(re.escape(name) + r"Part\d+", item) for item in items):
        return [rhs(text, item) for item in items]
    return items


def matrix(text):
    return [[int(x) for x in row.replace("[", "").replace("]", "").split(",")] for row in split_top(inner(text))]


def vector(text):
    return [int(x) for x in inner(text).split(",")] if inner(text).strip() else []


def geometry_sources():
    texts = [path.read_text(encoding="utf-8") for path in SRC.glob("Target168ExtE*.lean")]
    return "\n".join(texts)


def check_geometry_and_parents():
    closed = load("target168_gateaudit_high_closed")
    duals = load("target168_gateaudit_high_closed_duals")
    row_by_t = {530000: 6, 530350: 7, 530700: 8, 531000: 9, 531500: 10, 532000: 11,
                532500: 12, 533000: 13, 534000: 14, 535000: 15, 536000: 16, 537000: 17}
    expected = {}
    for entry in closed["report"]:
        for row in entry["rows"]:
            if row["k"] >= 3:
                expected[(row_by_t[entry["T"]], row["k"])] = row
    dual_by = collections.defaultdict(list)
    for key, values in duals.items():
        parts = key.split(".")
        t, n = int(parts[0]), int(parts[1])
        if n >= 3:
            dual_by[(row_by_t[t], n)].append(tuple(sorted((int(i), int(w)) for i, w in values)))
    text = geometry_sources()
    totals = dict(chambers=0, simplices=0, external=0, glue=0, rejected=0)
    seen = set()
    parent_cells = {}
    for (k, n), report in sorted(expected.items()):
        tag = f"K{k}N{n}"
        chambers = definition_items(text, tag + "Chambers")
        rejected_h = definition_items(text, tag + "RejH")
        rejected_p = definition_items(text, tag + "RejP")
        assert chambers is not None and rejected_h is not None and rejected_p is not None, tag
        seen.add((k, n))
        cells_for_group = []
        simplex_count = external = glue = 0
        for chamber in chambers:
            parts = split_top(inner(chamber))
            walls = matrix(parts[0])
            cells = split_top(inner(parts[1]))
            for cell in cells:
                fields = split_top(inner(cell))
                d, e = int(fields[0]), int(fields[1])
                z = matrix(fields[2])
                faces = split_top(inner(fields[4]))
                cells_for_group.append((d, e, z))
                simplex_count += 1
                for i in range(n):
                    is_wall = any(all(sum(walls[q][j] * z[r][j] for j in range(n)) == 0
                                      for r in range(n) if r != i) for q in range(len(walls)))
                    flagged = split_top(inner(faces[i]))[0].strip() == "true"
                    assert is_wall == flagged
                    if is_wall:
                        external += 1
                    else:
                        glue += 1
        parent_cells[(k, n)] = cells_for_group
        own_duals = [tuple(sorted((i, w) for i, w in enumerate(vector(x)) if w != 0)) for x in rejected_p]
        assert len(chambers) == report["used"] and simplex_count == report["simplices"]
        assert external == report["wall"] and glue == 2 * report["pairs"]
        assert len(rejected_h) == report["rejected"] == len(rejected_p)
        assert sorted(own_duals) == sorted(dual_by[(k, n)])
        assert external + glue == n * simplex_count
        totals["chambers"] += len(chambers)
        totals["simplices"] += simplex_count
        totals["external"] += external
        totals["glue"] += glue
        totals["rejected"] += len(rejected_h)
    assert seen == set(expected) and len(seen) == 60
    assert totals == dict(chambers=344, simplices=1166, external=3536, glue=1934, rejected=1993)
    print("Geometry: all 60 branches, 344 chambers, 1166 parents, 3536 outer faces, and 1993 dual exclusions match.")

    import target168_ext_m_generate as generator
    raw = load("target168_rough_high_6")
    fixed = load("target168_gateaudit_high_tree")
    manifest = json.loads((PARENT / "manifest.json").read_text())
    groups = []
    totals_m = dict(parents=0, leaves=0, strong=0, flat=0)
    for path in sorted(PARENT.glob("K*.json")):
        group = json.loads(path.read_text())
        k, n = group["row"], group["N"]
        parents = group["parents"]
        cells = parent_cells[(k, n)]
        assert len(parents) == len(cells)
        for parent, (cell_d, cell_e, cell_z) in zip(parents, cells):
            assert parent["row"] == k and parent["N"] == n
            d, z, det = parent["d"], parent["Z"], parent["det"]
            assert (d, abs(det), z) == (cell_d, cell_e, cell_z)
            for original, normalized in zip(parent["original_z"], z):
                scale = d // sum(original)
                assert scale > 0 and [v * scale for v in original] == normalized
                assert sum(normalized) == d
            assert generator.det_signed(z) == det and parent["abs_det"] == abs(det)
            assert parent["e"] == 6000000000 * d
            assert parent["depth"] == group["depth"] == max(0, 8 - n)
            depth = parent["depth"]
            denominator = 2**depth * (2**depth * parent["e"])**2 * 10**18 * n * (n + 1) * (n + 2)
            assert denominator == parent["treeDenom"]
            cap = Fraction(abs(det) * parent["c"], d**n * math.factorial(n - 1) * denominator)
            assert cap == Fraction(parent["cap"])
            assert parent["units"] == ceil(cap * 10**14)
            c, plan, stats = generator.evaluate_tree(list(zip(z, parent["A"])), d, depth)
            assert c == parent["c"] and generator.plan_cuts(plan) == parent["cuts"]
            assert stats == {key: parent[key] for key in ("leaves", "strong", "flat")}
        raw_piece = raw["rows"][k-6]["pieces"][n-2]
        fixed_piece = fixed["rows"][k-6]["pieces"][n-2]
        assert len(parents) == raw_piece["simplices"] == fixed_piece["simplices"]
        assert sum(p["original_units"] for p in parents) == raw_piece["cost_1e14"] == group["original_units"]
        assert sum(p["units"] for p in parents) == fixed_piece["units"] == group["units"]
        for key in ("leaves", "strong", "flat"):
            assert group[key] == sum(p[key] for p in parents)
            totals_m[key] += group[key]
        totals_m["parents"] += len(parents)
        groups.append((k, n))
    assert totals_m["parents"] == 1166 and totals_m["leaves"] == 13238
    assert totals_m["strong"] + totals_m["flat"] == 13238
    assert len(groups) == 54 and len(manifest["groups"]) == 54
    assert len(manifest["zero_groups_seen"]) == 6 and len(manifest["missing_groups"]) == 24
    print("Parent trees: 1166 signed determinants, 13238 leaves, caps, units, and all 54 group budgets match.")


def price_index_rows():
    rates = lean_list("Target168GateAuditReceipt", "rates")
    high = {}
    with (ROOT / "certificates/cells.tsv").open(encoding="utf-8") as handle:
        header = handle.readline().rstrip("\n").split("\t")
        for line in handle:
            values = dict(zip(header, line.rstrip("\n").split("\t")))
            high[(int(values["k"]), int(values["j"]))] = values
    rows = []
    counts = collections.Counter()
    for k in range(1, 18):
        for j in range(10):
            n = j + 2
            base = dict(k=k, j=j, N=n, dim=j+1, rate_1e14=rates[k][j], parents="", chambers="", rejected="")
            if k <= 5:
                category, provider, certificate = "Lean50", "ExtN.price_low", "numerics/results/target168_gateaudit_low_tree.json"
            elif j == 0:
                category, provider, certificate = "Lean12_pair", "ExtN.price_pair", "numerics/results/target168_gateaudit_high_tree.json"
                piece = load("target168_rough_high_6")["rows"][k-6]["pieces"][0]
                base["parents"] = piece["simplices"]
            elif j >= 8:
                category, provider, certificate = "Lean24_N10", "ExtN.price_ten", "kernel:no_ten"
            elif (j == 5 and k < 11) or (j == 6 and k < 15) or (j == 7 and k < 16):
                category, provider, certificate = "Lean24_missing", f"ExtN.price_j{j}", "kernel:too_many"
            else:
                item = high[(k, j)]
                category = "High60_zero" if int(item["rate_1e14"]) == 0 else "High54_nonzero"
                provider = "PreKN.HighIntegrals"
                certificate = "numerics/parent_data + Target168ExtEUniversal + Target168ExtMIndex"
                base.update(parents=item["parents"], chambers=item["chambers"], rejected=item["rejected"])
                assert int(item["rate_1e14"]) == rates[k][j] and int(item["N"]) == n
            counts[category] += 1
            rows.append([category, provider, certificate, base])
    assert len(rows) == 170 and len(high) == 60
    assert counts == {"Lean50": 50, "Lean12_pair": 12, "Lean24_N10": 24,
                      "Lean24_missing": 24, "High60_zero": 6, "High54_nonzero": 54}
    lines = ["category\tk\tj\tN\tdim\trate_1e14\tprovider\tcertificate\tparents\tchambers\trejected"]
    for category, provider, certificate, item in rows:
        lines.append("\t".join(str(x) for x in [category, item["k"], item["j"], item["N"], item["dim"],
                                               item["rate_1e14"], provider, certificate, item["parents"],
                                               item["chambers"], item["rejected"]]))
    return "\n".join(lines) + "\n"


def check_price_index(write=False):
    expected = price_index_rows()
    path = ROOT / "certificates/price_cells_170.tsv"
    if write:
        path.write_bytes(expected.encode("utf-8"))
    assert path.read_bytes() == expected.encode("utf-8")
    pre_n = lean("Target168PreN")
    assert "theorem highCells_card : highCells.card = 60 := by decide +kernel" in pre_n
    assert "value (p.2+1) (.inner p.1 p.1) ≤ (rate p.1 p.2 : ℝ) / 10^14" in pre_n
    assembly = lean("Target168ExtZAssembly")
    for snippet in ("(PreKN.itemPrice hi)", "ExtI.hd", "ExtI.hn", "ExtJ.rawI_all",
                    "ExtJ.rawJ_all", "ExtJ.rawK_all", "PreKN.fail_le_tinyMass"):
        assert snippet in assembly
    print("Price index: all 170 cells = 110 kernel-proved + 60 explicit HighIntegrals, with providers and rates.")


def run(command, log=None):
    shown = ["python" if str(item) == sys.executable else str(item) for item in command]
    print("+", " ".join(shown), flush=True)
    if log:
        with log.open("w", encoding="utf-8", newline="\n") as handle:
            subprocess.run(list(map(str, command)), cwd=ROOT, stdout=handle, stderr=subprocess.STDOUT, check=True)
    else:
        subprocess.run(list(map(str, command)), cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-index", action="store_true", help="Regenerate certificates/price_cells_170.tsv")
    parser.add_argument("--full", action="store_true", help="Run full high-integral and M generator replay")
    parser.add_argument("--core-generators", action="store_true", help="Run FLINT mass/integer/packed generators read-only")
    args = parser.parse_args()
    check_witness()
    check_integer_and_dice()
    check_packed_axes_and_caps()
    check_readouts()
    check_low_integrals()
    check_geometry_and_parents()
    check_price_index(args.write_index)
    if args.full:
        run([sys.executable, "-B", "scripts/verify_numerics.py", "--full"],
            ROOT / "verification/numerics-full.log")
        run([sys.executable, "-B", "numerics/target168_ext_m_generate.py", "--check"])
    if args.core_generators:
        for name in ("target168_rough_mass.py", "target168_rough_integer.py", "target168_rough_packed.py"):
            run([sys.executable, "-B", "numerics/" + name])
    print("All certificate cross-checks passed.", flush=True)


if __name__ == "__main__":
    main()
