# Contributing

Contributions should preserve the exact mathematical interfaces of `PrimeGap37.ExtZ.gap168` and the original 37-dimensional F3 witness-2 argument.

## Requirements

- Use Lean 4.35.0 and the revisions fixed in `lake-manifest.json`.
- Preserve declarations, proof terms, imports, namespaces, options, witnesses, numerical tables, and quantifiers unless a change is explicitly reviewed.
- Keep the seven analytic inputs and 60 fixed integral inputs explicit. Do not replace them with new axioms, `sorry`, `admit`, `native_decide`, trusted evaluation, or a stronger unproved theorem.
- Do not introduce GRH, a different smoothing function, weight, measure, decomposition, root, trial, or normalization as a substitute for the original objects.
- Write code comments and documentation in English. Update source provenance and hashes after every reviewed change.
- Keep generated caches, `.olean` files, probe programs, failed experiments, historical logs, credentials, proxy settings, and agent or SSH configuration out of the repository.

## Review checks

Run the checks that cover your change:

```bash
python -B scripts/check_release.py --require-sums
python -B scripts/verify_numerics.py --full
python -B scripts/verify_certificates.py --full
python -B scripts/reproduce.py
```

Use `python -B scripts/verify_certificates.py --core-generators` for the FLINT core replay and `python -B scripts/reproduce.py --no-cache` for an all-source formal build. Explain any unchecked item in the change description.

For a change to `ExtZ.gap168` or its dependencies, include the resulting theorem type and `#print axioms` output, and separately list every explicit hypothesis. For a numerical change, include the exact receipt, generator version, rational or interval evidence, and the affected rows of `certificates/price_cells_170.tsv`.
