# Verification record

## Formal environment and Z assembly

The actual compiler was:

```text
Lean (version 4.35.0, x86_64-w64-windows-gnu,
commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

The original Z package reported its first Assembly build as successful and its new-output `replay02` incremental replay as exit 0 for Probe, Assembly, and Audit. The release does not include the probe or historical failure logs.

The release copies then passed an independent incremental import compilation of `Target168ExtZAssembly` and `Target168ExtZAudit`, both exit 0. No full upstream rebuild was performed locally. See:

- `verification/local-incremental.log`
- `verification/local-lean-version.txt`
- `verification/local-Target168ExtZAssembly.log`
- `verification/local-Target168ExtZAudit.log`

The three public results print exactly `[propext, Classical.choice, Quot.sound]`. The logs also print the seven analytic inputs and `PreKN.HighIntegrals`; those explicit theorem parameters remain part of the result. No `sorryAx`, `Lean.ofReduceBool`, trusted compiler evaluation, new GRH axiom, or unauthorized geometric axiom appears in the Z audit.

## Source closure and integrity

`verification/static-check.log` records:

- 1061 Lean modules reachable from the four roots, with no unresolved non-Mathlib imports and no unreferenced source modules;
- release SHA256 and comment-free code-projection checks for every module;
- no `sorry`, `admit`, or `native_decide` in the code projections;
- nine pinned dependency revisions;
- 35 core receipts, 54 parent-tree files, 12 upper-gate readout records, and the complete 170-cell index.

`SOURCE_MANIFEST.tsv` identifies the source and release hash of every Lean module. Fifteen modules had 298 Chinese comments removed. `Target168ExtTS` additionally restores the original `SSelection` variable scope, and `Target168ExtO` restores the `Hits` binder; these scope repairs do not change the theorem statements, proof bodies, or numerical literals. The other modules were byte-preserved. `numerics/PROVENANCE.tsv` distinguishes byte-preserved receipts from release-relative script adaptations and newly generated release drivers.

## Certificate replay

`verification/certificate-check.log` records standard-library checks of:

- every witness integer and both actual Lean literal sources;
- 720 exact 40-subcell counts, `readD`, `readN`, and rational endpoint directions;
- 22 one-axis integers, three raw `T_r` values, three caps, and the weighted sum;
- 12 raw readouts, 440 modular residue groups, CRT reconstruction, independent residue records, mixed-radix records, and book ticks;
- all five low rows and three 256-leaf trees;
- all 60 E branches, 344 chambers, 1166 parents, 3536 outer faces, and 1993 dual exclusions;
- all 1166 signed Bareiss determinants, 13238 M leaves, exact fee ceilings, and 54 group budgets;
- all 170 price cells and their providers.

`verification/certificate-full.log` additionally records the full high integral replay and the M generator's verbatim comparison of all 54 Lean groups and JSON files. `verification/numerics-full.log` contains the detailed high replay output.

`verification/core-generators.log` records a successful python-flint 0.9.0 run of the mass, integer, and packed generators without `--write`, including exact erasure, D/N, three raw lower-gate values, and all cap comparisons.

The release-path-aware NTT checker also passed all four original receipts, and the corrected Node driver generated all 60 E branches with 344 chambers, 1166 parent simplices, and 1993 rejected branches.

## Project build and external inputs

The `ProjectFix` server run used Lean 4.35.0 and the nine fixed dependency revisions. `python -B scripts/reproduce.py` exited 0 after completing 10105 jobs. Direct Assembly and Audit compilations both exited 0. The three public results print exactly `[propext, Classical.choice, Quot.sound]`; the seven analytic parameters and the 60 fixed integral premises remain explicit theorem parameters.

The external 186 projection was verified on the local machine before packaging. Its projection source SHA-256 is `2cc360d8690166a064a59bb4335db4896e0fb42b4c580b86c7a643a0b02255e1`, its artifact SHA-256 is `44cd6692f9c7b921e75fb04f2d30c1e2d158cc8d47d1b768bea47b3495c8ef8a`, and the canonical source SHA-256 is `9836dda15d39e2bbc7168e9f7f4247d0c0702767791af5fcac9233155c31b078`. The unchanged Opening cache is a separate input with source SHA-256 `30f8ebd0f4887b02fd4327a33490903ceb7fe9cb922b23f1fe9ccff6bc14b089` and artifact SHA-256 `f4f8c007240fd8f83d33b57381df318121081ef50a8e84370be06c2bf6914477`. These external input verification records are distinct from the result of the project build.
