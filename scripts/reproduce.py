"""Fetch pinned dependencies and perform a clean server-side formal build."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "lake-manifest.json"


def run(command):
    print("+", " ".join(command), flush=True)
    subprocess.run(command, cwd=ROOT, check=True)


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
