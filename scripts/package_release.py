"""Generate SHA256SUMS.txt and a deterministic upload ZIP after static checks."""
import hashlib
from pathlib import Path
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parent.parent
SUMS = ROOT / "SHA256SUMS.txt"
ARCHIVE = ROOT / "prime-gaps-168-upload.zip"


def generated(relative):
    if relative.parts[0] == "external_inputs":
        return False
    parts = relative.parts
    return (parts[0] in {".git", ".lake", "build", "logs", ".tools", "__pycache__"}
            or relative.name in {"SHA256SUMS.txt", "prime-gaps-168-upload.zip"}
            or relative.suffix in {".olean", ".ilean", ".pyc"}
            or "runtime" in parts or "replayed" in parts)


def release_files():
    return sorted((path for path in ROOT.rglob("*")
                   if path.is_file() and not generated(path.relative_to(ROOT))),
                  key=lambda path: path.relative_to(ROOT).as_posix())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    if SUMS.exists():
        SUMS.unlink()
    subprocess.run([sys.executable, "-B", "scripts/check_release.py"], cwd=ROOT, check=True)
    files = release_files()
    SUMS.write_text("".join(f"{digest(path)}  {path.relative_to(ROOT).as_posix()}\n" for path in files),
                    encoding="utf-8", newline="\n")
    subprocess.run([sys.executable, "-B", "scripts/check_release.py", "--require-sums"], cwd=ROOT, check=True)
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path in files + [SUMS]:
            relative = path.relative_to(ROOT).as_posix()
            info = zipfile.ZipInfo("prime-gaps-168/" + relative, (2026, 12, 14, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = (0o755 if path.suffix in {".py", ".sh"} else 0o644) << 16
            archive.writestr(info, path.read_bytes())
    with zipfile.ZipFile(ARCHIVE) as archive:
        assert archive.testzip() is None
        assert len(archive.namelist()) == len(files) + 1
    print(f"Release files covered by SHA256SUMS: {len(files) + 1}")
    print(f"ZIP entries: {len(files) + 1}")
    print(f"ZIP bytes: {ARCHIVE.stat().st_size}")
    print(f"ZIP SHA256: {digest(ARCHIVE)}")


if __name__ == "__main__":
    main()
