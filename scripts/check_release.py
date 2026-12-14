"""Static, self-contained release integrity and import-closure checks."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parent.parent
HAN = re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff]")
IMPORT = re.compile(r"(?m)^\s*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.']*)")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide)\b")
EXTERNAL_INPUTS = {
    "external_inputs/PrimeGaps186.olean": "44cd6692f9c7b921e75fb04f2d30c1e2d158cc8d47d1b768bea47b3495c8ef8a",
    "external_inputs/PrimeGaps186Projection.lean": "2cc360d8690166a064a59bb4335db4896e0fb42b4c580b86c7a643a0b02255e1",
    "external_inputs/Target168PeriodFrontOpening.olean": "f4f8c007240fd8f83d33b57381df318121081ef50a8e84370be06c2bf6914477",
    "external_inputs/Target168PeriodFrontOpening.lean": "30f8ebd0f4887b02fd4327a33490903ceb7fe9cb922b23f1fe9ccff6bc14b089",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def projection(text):
    output = []
    i = 0
    while i < len(text):
        if text.startswith('"', i):
            start = i
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            output.append(text[start:i])
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            output.append(" ")
        elif text.startswith("/-", i):
            i += 2
            depth = 1
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            assert depth == 0
            output.append(" ")
        else:
            output.append(text[i])
            i += 1
    return "".join(output)


def generated(relative):
    if relative.parts[0] == "external_inputs":
        return False
    parts = relative.parts
    return (parts[0] in {".git", ".lake", "build", "logs", ".tools", "__pycache__"}
            or relative.name in {"SHA256SUMS.txt", "prime-gaps-168-upload.zip"}
            or relative.suffix in {".olean", ".ilean", ".pyc"}
            or "runtime" in parts or "replayed" in parts)


def check_manifest():
    rows = (ROOT / "SOURCE_MANIFEST.tsv").read_text(encoding="utf-8").splitlines()
    header = rows[0].split("\t")
    records = [dict(zip(header, line.split("\t"))) for line in rows[1:]]
    closure = json.loads((ROOT / "verification/closure.json").read_text())
    assert len(records) == closure["local_module_count"] == 1061
    modules = {}
    for row in records:
        path = ROOT / row["path"]
        assert path.is_file() and sha(path) == row["release_sha256"], row["path"]
        text = path.read_bytes().decode("utf-8")
        projected = projection(text)
        assert hashlib.sha256(projected.encode("utf-8")).hexdigest() == row["code_projection_sha256"], row["path"]
        assert not FORBIDDEN.search(projected), row["path"]
        assert not HAN.search(text), row["path"]
        modules[row["module"]] = (path, text)
    assert set(modules) == {row["module"] for row in records}
    graph = {name: IMPORT.findall(text) for name, (_, text) in modules.items()}
    external = set(closure["external_imports"])
    unresolved = sorted({imp for imports in graph.values() for imp in imports
                         if imp not in modules and imp not in external})
    assert not unresolved, unresolved
    reachable = set()
    queue = list(closure["entry_points"])
    while queue:
        module = queue.pop()
        if module in external or module in reachable:
            continue
        assert module in modules, module
        reachable.add(module)
        queue.extend(graph[module])
    assert reachable == set(modules), f"Unreferenced modules: {sorted(set(modules) - reachable)}"
    print(f"Lean closure: {len(modules)} modules, four roots, no unresolved imports or unused files.")
    print("Source hashes, code projections, and forbidden-proof-token scans passed.")


def check_configuration():
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    assert toolchain == "leanprover/lean4:v4.35.0"
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    assert config["name"] == manifest["name"] == "PrimeGaps168"
    assert manifest["fixedToolchain"] and config["fixedToolchain"]
    assert set(config["defaultTargets"]) == set(config["lean_lib"][0]["roots"])
    assert len(config["defaultTargets"]) == 4
    requirements = {item["name"]: item for item in config["require"]}
    for package in manifest["packages"]:
        assert package["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", package["rev"])
        assert package["url"].startswith("https://github.com/")
        assert package["name"] in requirements or package["inherited"]
    assert requirements["mathlib"]["rev"] == manifest["packages"][0]["rev"]
    assert len(manifest["packages"]) == 9
    print("Build configuration: Lean 4.35.0 and nine fixed git revisions are pinned.")


def check_external_inputs():
    for relative, wanted in EXTERNAL_INPUTS.items():
        path = ROOT / relative
        assert path.is_file() and sha(path) == wanted, relative
    for relative in ("external_inputs/PrimeGaps186Projection.lean",
                     "external_inputs/Target168PeriodFrontOpening.lean"):
        text = (ROOT / relative).read_bytes().decode("utf-8")
        assert not FORBIDDEN.search(projection(text)), relative
        assert not HAN.search(text), relative
    assert sha(ROOT / "external_inputs/Target168PeriodFrontOpening.lean") == sha(ROOT / "src/Target168PeriodFrontOpening.lean")
    print("External inputs: locally verified 186 projection and unchanged Opening cache, with fixed SHA-256.")


def check_certificates():
    core = list((ROOT / "numerics/results").glob("*.json"))
    parents = list((ROOT / "numerics/parent_data").glob("K*.json"))
    assert len(core) == 35 and len(parents) == 54
    assert (ROOT / "numerics/parent_data/manifest.json").is_file()
    index = (ROOT / "certificates/price_cells_170.tsv").read_text(encoding="utf-8").splitlines()
    assert len(index) == 171 and index[0].startswith("category\tk\tj\tN")
    assert (ROOT / "certificates/cells.tsv").read_text(encoding="utf-8").splitlines()[0].startswith("k\tj\tN")
    for i in range(4):
        for kind in ("rational", "ntt_check", "linecheck"):
            assert (ROOT / f"numerics/results/target168_helmcert_{kind}_{i}.json").is_file()
    for name in ("target168_rough_witness_2.json", "target168_rough_dice.json",
                 "target168_rough_integer.json", "target168_rough_packed.json"):
        assert (ROOT / "numerics/results" / name).is_file()
    print("Certificates: 35 core receipts, 54 parent-tree receipts, 12 gate-readout records, and 170 indexed cells present.")


def check_sums(required):
    path = ROOT / "SHA256SUMS.txt"
    if not path.exists():
        assert not required, "SHA256SUMS.txt is missing"
        return
    covered = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, relative = line.split("  ", 1)
        assert re.fullmatch(r"[0-9a-f]{64}", digest)
        file = ROOT / relative
        assert file.is_file() and sha(file) == digest, relative
        covered.add(Path(relative))
    actual = {p.relative_to(ROOT) for p in ROOT.rglob("*") if p.is_file() and not generated(p.relative_to(ROOT))}
    assert actual == covered, f"Checksum coverage differs: missing={sorted(map(str, actual-covered))}, extra={sorted(map(str, covered-actual))}"
    print(f"SHA256SUMS: all {len(covered)} release files covered and verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-sums", action="store_true")
    args = parser.parse_args()
    check_manifest()
    check_configuration()
    check_external_inputs()
    check_certificates()
    for path in ROOT.rglob("*"):
        if not path.is_file():
            continue
        relative = path.relative_to(ROOT)
        if generated(relative):
            continue
        if relative.parts[0] == "external_inputs" and relative.suffix == ".olean":
            continue
        assert path.suffix not in {".olean", ".ilean", ".pyc", ".zip"}, relative
        lowered_parts = [part.lower() for part in relative.parts]
        assert not any(part in {"ssh", "proxy", "credential", "credentials", "secret", "probe", "replay01"}
                       or part.startswith(("ssh_", "proxy_", "secret_")) for part in lowered_parts), relative
        if path.suffix in {".md", ".py", ".js", ".tsv", ".lean", ".toml", ".json", ".txt", ".c"}:
            text = path.read_text(encoding="utf-8")
            assert not HAN.search(text), f"Chinese text in release copy: {relative}"
            local_markers = ("C:" + "\\Users\\", "D:" + "\\frontiermath",
                             "/mnt/d/" + "frontiermath", "/data/" + "pg168")
            assert not any(marker in text for marker in local_markers), relative
    check_sums(args.require_sums)
    print("Static release checks passed.")


if __name__ == "__main__":
    main()
