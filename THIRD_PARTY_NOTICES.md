# Third-party notices

The release is under Apache License 2.0 (`LICENSE`). The source files retain their upstream attribution comments. Modifications for this release include comment removal in 15 files, two scope-only binder restorations, and release-specific build, verification, replay, and path configuration.

## Incorporated proof developments

Portions of the included 186/182 proof development carry the following attributions in their file headers:

- **FormalPantheon contributors**, <https://github.com/frenzymath/FormalPantheon/tree/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1>, Apache-2.0. Adapted finite-field, Dirichlet L-function, large-sieve, Bombieri–Vinogradov, Maynard/Selberg, congruence-counting, and tail arguments.
- **PrimeNumberTheoremAnd (PNT+) contributors**, <https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/47fa48680663df41146704d02a5b092d792bd5b9>, Apache-2.0. Adapted portions of the Mertens development and related arguments.
- **Axiom Math / PrimeGapsLib**, <https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477>, Apache-2.0. Copyright (c) 2026 Axiom Math. Adapted finite-product and divisor-support arguments identified in the file headers.

These notices describe adapted portions; they do not assign authorship of independent work to those projects.

## External build dependencies

Lean and Mathlib are distributed under Apache-2.0. Their transitive packages are retrieved separately at the revisions listed in `DEPENDENCIES.md`; their own LICENSE files apply. They are not vendored as source in this archive.

## Mathematical literature

The formal statement uses explicit literature-layer assumptions associated with Polymath8a; Fouvry, Kowalski, and Michel; Song–Yue; Deligne; Katz; Fu; Laumon; and the QST results identified in the proof comments. The paper PDF is included at `paper/main.pdf`. The seven actual Lean input types are listed in `README.md` and printed in `verification/local-Target168ExtZAudit.log`.

The fixed numerical certificates and replay programs are included as project data. Their internal hashes and historical path metadata are retained to preserve receipt integrity; those metadata strings are not build dependencies.
