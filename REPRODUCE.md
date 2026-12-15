# Reproduction

All commands use release-relative paths. The only project repository is <https://github.com/Clrs17/PrimeGaps168>.

## 1. Check out an immutable release

```bash
git clone https://github.com/Clrs17/PrimeGaps168.git
cd PrimeGaps168
git checkout <RELEASE_COMMIT_SHA>
```

Use the commit supplied with the release or server run, then record `git rev-parse HEAD`. Install Lean 4.35.0 through elan, Git, and Python 3.12 or newer. Exact dependency revisions and optional numerical tools are listed in `DEPENDENCIES.md`.

The locally verified external 186 projection and the unchanged Opening cache are included under `external_inputs/`. Their source and artifact SHA-256 values are recorded in `external_inputs/PROVENANCE.tsv` and checked before the formal build. The 186 input's completed local verification is separate from the project build being reproduced here.

## 2. Verify uploaded bytes and the source closure

```bash
python -B scripts/check_release.py --require-sums
sha256sum -c SHA256SUMS.txt
```

The Python check covers every file, all 1061 Lean modules, the four import roots, source and code-projection hashes, fixed dependency revisions, and required certificates. The `sha256sum` command is optional on systems without GNU coreutils.

## 3. Replay the numerical evidence

The standard-library suite checks the witness, 40-subcell counts, exact D/N, lower-gate integers, all 12 upper-gate readouts, low trees, E chamber data, M parent trees, and all 170 price cells:

```bash
python -B scripts/verify_certificates.py
```

Run the complete exact high integral replay and the M generator comparison with:

```bash
python -B scripts/verify_numerics.py --full
python -B scripts/verify_certificates.py --full
```

The latter regenerates the expected text of all 54 M group modules and all parent JSON files in memory and compares them with the uploaded versions. It also replays the rational upper bounds, independent fan, closed facets, excluded-branch duals, and `10^18` fixed-point tree.

### FLINT core generators

With python-flint 0.9.0 installed, run:

```bash
python -B scripts/verify_certificates.py --core-generators
```

This invokes `target168_rough_mass.py`, `target168_rough_integer.py`, and `target168_rough_packed.py` without their `--write` options. The recorded run verified the exact erasure, D/N, all three raw `T_r` values, and the cap comparisons.

### Optional independent NTT and mixed-radix replay

Build the included C helper with a C11 compiler:

```bash
mkdir -p numerics/runtime numerics/replayed
gcc -O3 -march=native -fPIC -shared -std=c11 -Wall -Wextra -Werror \
  numerics/target168_helmcert_ntt.c -o numerics/runtime/ntt.so
python -B numerics/target168_helmcert_ntt_check.py
python -B numerics/target168_helmcert_linecheck.py
```

These commands require python-flint 0.9.0 and write independent results to `numerics/replayed`. `target168_helmcert_rational.py --all` is also included for complete NTT regeneration; it rewrites its same-named rational receipts and should be run only in a disposable checkout. The default release checks use the stored residues and do not regenerate them.

### Optional exact E generation

With Node.js 22.14.0:

```bash
node numerics/geometry/replay.js
```

This regenerates all 60 full E branches as JSON and Lean files under `numerics/replayed/geometry`, using exact BigInt arithmetic. The local environment did not run Node because it was unavailable; the independent Python structural and exact-fee checks of the uploaded E data were run successfully. The later server `ProjectFix` run completed the original Node E replay with exit 0 and verified that all 60 Lean files and 60 JSON files were byte-identical to the independent E60 outputs.

## 4. Build the formal development

From a fresh checkout without `.lake`:

```bash
python -B scripts/reproduce.py
```

The script performs the static checks and standard numerical checks, clones and verifies all nine pinned git dependencies, validates and materializes the two explicit external inputs, creates the relative log directories used by existing `run_cmd` statements, and builds these `.olean` targets and their dependencies:

- `Target168ExtZAssembly`
- `Target168ExtZAudit`
- `Target168ExtEUniversal`
- `Target168ExtMIndex`

It uses the official Mathlib cache by default. For an all-source dependency build:

```bash
python -B scripts/reproduce.py --no-cache
```

To include the full high/M replay and FLINT core generators before the formal build:

```bash
python -B scripts/reproduce.py --full-numerics
```

The script does not run `lake update`, because that command can upgrade dependencies. Existing dependency checkouts must match the manifest exactly.

## 5. Inspect the theorem and axioms

The Assembly and Audit logs print `PrimeGap37.ExtZ.distribution_root`, `PrimeGap37.ExtZ.margin_values_actual`, and `PrimeGap37.ExtZ.gap168`, each with:

```text
[propext, Classical.choice, Quot.sound]
```

The theorem still has the seven analytic parameters and `PreKN.HighIntegrals` shown in `README.md`. The axiom print is a kernel dependency audit of the proof term, not a discharge of those parameters.

## 6. Record the build status

The release was checked by incremental compilation of the two Z entry modules on Lean 4.35.0 and by the static and numerical suites documented in `VERIFICATION.md`. The subsequent `ProjectFix` server run completed the standard reproduction command with exit 0 and 10105 jobs. Direct Assembly and Audit compilations both exited 0; their `#print axioms` output for `distribution_root`, `margin_values_actual`, and `gap168` is exactly `[propext, Classical.choice, Quot.sound]`.
