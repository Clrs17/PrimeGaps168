"""Fetch pinned dependencies and perform a clean server-side formal build."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "lake-manifest.json"


def run(command):
    print("+", " ".join(command), flush=True)
    subprocess.run(command, cwd=ROOT, check=True)


def materialize_external_inputs():
    expected = {
        "PrimeGaps186.olean": "44cd6692f9c7b921e75fb04f2d30c1e2d158cc8d47d1b768bea47b3495c8ef8a",
        "PrimeGaps186Projection.lean": "2cc360d8690166a064a59bb4335db4896e0fb42b4c580b86c7a643a0b02255e1",
        "Target168PeriodFrontOpening.olean": "f4f8c007240fd8f83d33b57381df318121081ef50a8e84370be06c2bf6914477",
        "Target168PeriodFrontOpening.lean": "30f8ebd0f4887b02fd4327a33490903ceb7fe9cb922b23f1fe9ccff6bc14b089",
    }
    for name, wanted in expected.items():
        path = ROOT / "external_inputs" / name
        if not path.is_file():
            raise RuntimeError(f"Missing explicitly verified external input: {path}")
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != wanted:
            raise RuntimeError(f"External input {name} has {actual}; expected {wanted}")
        print(f"External input {name}: {actual}", flush=True)
    print("External 186 canonical source SHA-256: 9836dda15d39e2bbc7168e9f7f4247d0c0702767791af5fcac9233155c31b078", flush=True)
    for name in ("PrimeGaps186.olean", "Target168PeriodFrontOpening.olean"):
        artifact = ROOT / "external_inputs" / name
        destination = ROOT / ".lake" / "build" / "lib" / "lean" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(artifact, destination)
        actual = hashlib.sha256(destination.read_bytes()).hexdigest()
        if actual != expected[name]:
            raise RuntimeError(f"External artifact {name} changed while being materialized")


def materialize_dependencies():
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    packages_dir = ROOT / manifest["packagesDir"]
    for package in manifest["packages"]:
        if package["type"] != "git":
            raise RuntimeError(f"Unsupported dependency type: {package['type']}")
        name = package["name"]
        revision = package["rev"]
        destination = packages_dir / name
        if not destination.exists():
            destination.parent.mkdir(parents=True, exist_ok=True)
            run(["git", "clone", "--filter=blob:none", "--no-checkout", package["url"], str(destination)])
            run(["git", "-C", str(destination), "checkout", "--detach", revision])
        actual = subprocess.check_output(
            ["git", "-C", str(destination), "rev-parse", "HEAD"], text=True
        ).strip()
        if actual != revision:
            raise RuntimeError(f"{name} is at {actual}; expected pinned revision {revision}")
        if not (destination / package["configFile"]).is_file():
            raise RuntimeError(f"Missing Lake configuration for {name}")
        print(f"Pinned dependency {name}: {actual}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-cache", action="store_true", help="Build Mathlib and all dependencies from source")
    parser.add_argument("--full-numerics", action="store_true", help="Recompute all exact-arithmetic certificates")
    args = parser.parse_args()
    run([sys.executable, "-B", "scripts/check_release.py"])
    run([sys.executable, "-B", "scripts/verify_numerics.py"])
    certificates = [sys.executable, "-B", "scripts/verify_certificates.py"]
    if args.full_numerics:
        certificates += ["--full", "--core-generators"]
    run(certificates)
    materialize_dependencies()
    materialize_external_inputs()
    (ROOT / "logs").mkdir(exist_ok=True)
    (ROOT / ".tools/target168-ext-E/logs").mkdir(parents=True, exist_ok=True)
    if not args.no_cache:
        run(["lake", "exe", "cache", "get"])
    build = ["lake"]
    if args.no_cache:
        build.append("--no-cache")
    build += ["build", "+Target168ExtZAssembly:olean", "+Target168ExtZAudit:olean",
              "+Target168ExtEUniversal:olean", "+Target168ExtMIndex:olean"]
    run(build)
    print("Formal build and numerical verification completed successfully.", flush=True)


if __name__ == "__main__":
    main()
