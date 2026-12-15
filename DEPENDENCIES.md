# Dependencies

## Formal build

- **Lean 4.35.0**, toolchain `leanprover/lean4:v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- **Lake 5.0.0** from that toolchain.
- **Git** for retrieving pinned dependencies.
- **Python 3.12 or newer** for integrity checks and the reproduction driver. The recorded local interpreter was Python 3.12.7.

`lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` are sufficient for the Lake configuration. `scripts/reproduce.py` clones each repository below and checks out the exact detached revision. It verifies existing checkouts instead of replacing them. No `lake update`, GRH path package, undeclared local `.olean`, or original-worktree search path is used.

| Package | Retrieval URL | Fixed revision |
|---|---|---|
| mathlib | <https://github.com/leanprover-community/mathlib4.git> | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| plausible | <https://github.com/leanprover-community/plausible> | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| LeanSearchClient | <https://github.com/leanprover-community/LeanSearchClient> | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| importGraph | <https://github.com/leanprover-community/import-graph> | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| proofwidgets | <https://github.com/leanprover-community/ProofWidgets4> | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| aesop | <https://github.com/leanprover-community/aesop> | `4a174c490d8707121c4a9290800489f105d85e07` |
| Qq | <https://github.com/leanprover-community/quote4> | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| batteries | <https://github.com/leanprover-community/batteries> | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| Cli | <https://github.com/leanprover/lean4-cli> | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

By default, `lake exe cache get` retrieves the official Mathlib build cache after these revisions have been checked. `--no-cache` disables that optimization and compiles the dependencies from source.

## Numerical verification

The standard-library checks require only Python 3.12 or newer. They cover all 170 price cells, CRT reconstruction, 40-subcell counts, low trees, E geometry, and M parent fees.

The deeper core generators and independent NTT replay use:

- **python-flint 0.9.0** (`python -m pip install python-flint==0.9.0`). This is the version recorded in the interval-arithmetic receipts. Exact integer and rational checks use `fractions.Fraction`; interval evidence is retained in the original receipts.
- **GCC 15.2.0** or a compatible C11 compiler, only when rebuilding `numerics/target168_helmcert_ntt.c`. The C source and its SHA256 are included.
- **Node.js 22.14.0**, only for `numerics/geometry/replay.js`. The exact BigInt generator and emitter are included under `numerics/geometry/`. Node was not installed in the local verification environment, so this optional regeneration is not listed as locally executed.

All generated numerical files go to `numerics/runtime` or `numerics/replayed`, except deterministic generator commands explicitly documented as overwriting their own receipts in a disposable checkout. The default verification commands do not rewrite the certificates.

## Included source and data closure

- **1061 Lean modules** reachable from `Target168ExtZAssembly`, `Target168ExtZAudit`, `Target168ExtEUniversal`, and `Target168ExtMIndex`; 1059 are compiled locally and two are supplied as explicit verified inputs.
- **35 core JSON receipts**, **54 parent-tree JSON files**, one manifest, the 60-cell table, and the 170-cell index.
- **30 numerical generator programs**, the NTT C helper, the E JavaScript generator and emitter, and release replay drivers.
- One numerical reference copy of `Target168RoughWitness.lean`, used by the independent NTT generator. It is outside `src/` so Lean cannot load duplicate declarations alongside `Target168GateAuditPhysical`.

`SOURCE_MANIFEST.tsv` identifies the source and release hash of every Lean module. `SHA256SUMS.txt` covers every uploaded file. The locally verified 186 projection and unchanged Opening cache are included in `external_inputs/` with fixed source and artifact hashes in `PROVENANCE.tsv`; these are the only precompiled project inputs. No existing `.tools` installation, SSH account, remote workspace, proxy, agent configuration, hidden local search path, or undeclared source directory is required.
