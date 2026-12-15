# PrimeGaps168

PrimeGaps168 is a Lean 4 formalization of the fixed 37-dimensional F3 witness-2 argument for a prime-gap bound of 168. The project repository is <https://github.com/Clrs17/PrimeGaps168>.

The paper states the mathematical theorem \(H_1\leq168\) unconditionally. The Lean entry point `PrimeGap37.ExtZ.gap168` exposes seven explicit analytic literature inputs and 60 explicit fixed integral inequalities as function arguments. These parameters form the formal interface to the published results and certified numerical statements used by the proof.

## Paper

*Prime gaps of at most 168 from a 37-dimensional sieve: Finite integral certification and a Lean assembly*, by Xinrui Li, Zhejiang University.

**Hexagon: `2612.01881`**. The compiled 52-page paper is available at [`paper/main.pdf`](paper/main.pdf). It presents the unconditional mathematical theorem; the formal interface below records the exact Lean arguments.

## Formal entry point

The public entry point is `PrimeGap37.ExtZ.gap168` in `src/Target168ExtZAssembly.lean`:

```lean
PrimeGap37.ExtZ.gap168 :
  ExtR5.DeligneKatzRankFour 19 →
  ∀ {K : ℝ}, 0 ≤ K →
    PreFlat.WeilTwo → PreFlat.FKM K →
    ∀ {ρ : PreDiv.Triple → ℂ}, PreDiv.Removed ρ →
      (∀ (t : PreDiv.Triple) (a : ℕ), PreSecond.CRT t a) →
      (∀ᶠ x : ℕ in atTop, PreUX.sy_physical x) →
      (∀ᶠ x : ℕ in atTop, PreUX.sy_divisor x) →
      PreKN.HighIntegrals →
        liminf (fun n : ℕ =>
          (Nat.nth Nat.Prime (n + 1) : EReal) -
          (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168
```

`PrimeGap37.ExtZ.distribution_root` constructs the actual `RoughChoice.Distribution RoughChoice.root`. `PrimeGap37.ExtZ.margin_values_actual` supplies the margin from `PreKN.HighIntegrals`. The final call uses the original `PrimeGap37.RoughCost.conditional_values` with its eight arguments instantiated.

## The seven analytic inputs in the Lean interface

1. `ExtR5.DeligneKatzRankFour 19`: the normalized fourth hyper-Kloosterman bound for primes at least 19, following Polymath8a §6.7, Proposition 6.9 and Remark 6.10 with `m = 4`. Small primes are handled separately in Lean.
2. `PreFlat.WeilTwo`: the pointwise rank-two Weil bound for the zero-extended uncorrected trace.
3. `PreFlat.FKM K`, with `0 ≤ K`: the Fouvry–Kowalski–Michel rank-two correlation bound by `K√p`, retaining all distinctness and nonvanishing conditions.
4. `PreDiv.Removed ρ`: the local Fourier value formula and `A/b²` size bound after the first three-frequency Poisson extraction.
5. `∀ t a, PreSecond.CRT t a`: the finite DFT/CRT identity for the second Poisson extraction, including coprimality, the zero-frequency kernel, and conjugation on the outer leg.
6. `∀ᶠ x, PreUX.sy_physical x`: the Song–Yue Lemma 8.25 primitive shared sixth-power physical mean, specialized to the original translated intervals and unit subset.
7. `∀ᶠ x, PreUX.sy_divisor x`: the Song–Yue Lemma 8.28 selected divisor estimate on full positive-integer short intervals.

The underlying sheaf, monodromy, purity, and local Fourier results remain literature-layer inputs. No GRH axiom is introduced, and the final 182 or 186 prime-gap theorem is not used as a shortcut.

## The 60 fixed integral inputs and the other 110 cells

`PreKN.HighIntegrals` has the exact form

```lean
∀ p ∈ PreKN.highCells,
  GateAuditSpectrum.value (p.2+1) (.inner p.1 p.1) ≤
    (GateAuditSpectrum.rate p.1 p.2 : ℝ) / 10^14
```

There are 60 cells: 54 nonempty groups and six zero-price groups. The remaining 110 cells of the 17-by-10 table are proved in Lean: 50 low-row cells, 12 two-prime cells, 24 cells with at least ten prime factors, and 24 cells excluded by `Nλ > 1`.

`certificates/price_cells_170.tsv` indexes every cell, its `N = j+2`, rate, provider, and certificate. `certificates/cells.tsv` records the 60 explicit cells. The package includes the actual numerical receipts rather than links to them:

- the 37-dimensional witness, 40-subcell counts, exact denominator/numerator integers, 22 one-axis integers, and three lower-gate integer comparisons;
- four upper-gate modular reconstructions with 440 residue groups, independent residue checks, mixed-radix checks, and all 12 raw Lean readouts;
- five low integral receipts and their midpoint trees;
- 54 parent-tree JSON files with 1166 signed determinants, 13238 leaves, tree denominators, and fees;
- the final E chamber data in `Target168ExtEUniversal` and the M parent-tree proofs in `Target168ExtMIndex`, covering 344 chambers, 1166 parent simplices, and 1993 excluded branches;
- 35 core JSON receipts, generation scripts, exact rational or integer replay scripts, and SHA256 hashes.

## Build and reproduction

Use Lean **4.35.0** (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and the git revisions fixed in `lake-manifest.json`.

```bash
python -B scripts/check_release.py --require-sums
python -B scripts/reproduce.py
```

The reproduction script checks the release, verifies the certificates, clones each pinned dependency without running a version-upgrading `lake update`, and builds the four roots and their **1059 locally compiled Lean modules**. Two further modules in the 1061-module source closure are materialized from `external_inputs/`, giving 10105 build jobs. It uses the official Mathlib cache by default. For an all-source dependency build, use:

```bash
python -B scripts/reproduce.py --no-cache
```

See `REPRODUCE.md` for numerical replay, optional NTT and E generation, and `DEPENDENCIES.md` for every external version and retrieval method. The external 186 projection is a verified external input on the local machine; its source and artifact SHA-256 are fixed in `external_inputs/PROVENANCE.tsv` and checked by the reproduction script. The unchanged Opening cache is recorded separately in the same file. No hidden local search path or undeclared source directory is used.

## Verification status

- The original Z assembly completed on Lean 4.35.0. Its `replay02` incremental replay reported exit 0 for Probe, Assembly, and Audit.
- The release copies of `Target168ExtZAssembly` and `Target168ExtZAudit` also compiled incrementally with exit 0. The three public results print exactly `[propext, Classical.choice, Quot.sound]`. This axiom report does not remove the explicit theorem parameters listed above.
- Static closure, source hashes, all certificate cross-checks, the high integral replay, and the M generator comparison passed locally.
- The mass, integer, and packed generators also passed with python-flint 0.9.0, including exact D/N and all three lower-gate comparisons.
- The server `ProjectFix` run of `python -B scripts/reproduce.py` completed with exit 0 and 10105 jobs. Direct Assembly and Audit compilations also exited 0. The external 186 input was verified locally before packaging; this verification status is separate from the result of the project build.

Detailed records are in `VERIFICATION.md` and `verification/`.

## Source fidelity and contributions

The release contains the actual frozen source variants selected by the Z search order, including the single physical 186 projection and the PreS `IncidenceShearedBox`. Chinese comments were removed from 15 Lean files (298 comments). Two scope-only repairs restore the missing `SSelection` variables in `Target168ExtTS` and the `Hits` binder in `Target168ExtO`; the theorem statements, proof bodies, imports, namespaces, options, and numerical literals are otherwise preserved. `SOURCE_MANIFEST.tsv` records original and release SHA256 values plus a comment-free code-projection hash for every module.

Kimi K3.1 Pro designed the mathematical route, carried out the main derivations, closed the proof, and performed the final assembly formalization. OpenAI GPT 6.2 Astra contributed independent auditing, verification, corrections, and several inputs. MiniMax M4 contributed part of the formal translation. Xinrui Li supplied the prompts, assigned tasks, and organized the work.

Numerical JSON data are byte-preserved. Generator changes are limited to documented release-relative paths and output directories. See `CONTRIBUTING.md` for the review and contribution requirements, and `THIRD_PARTY_NOTICES.md` for upstream attribution. The project is distributed under Apache-2.0; see `LICENSE`.
