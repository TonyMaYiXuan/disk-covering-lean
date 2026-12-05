# Contributing

> **Note:** External pull requests are temporarily paused while the remaining
> cases up to `n = 33` are staged for public release. Bug reports and issue
> discussions remain welcome.

Once pull requests open, contributions that add new optimal disk-covering
cases, simplify or accelerate existing proofs, or improve verification and
documentation tooling are welcome under the repository's
[Apache-2.0](LICENSE) license.

## Architecture and style invariants

1. **Uniform case layout and isolation**: each `DiskCovering/N<n>/` follows the
   five-part layout (`Root/RadiusBounds.lean`, `Configuration.lean`,
   `Upper/Cover.lean`, `Lower/Bound.lean`, `Completion.lean`), exports `radius`,
   `centers`, `radius_bounds`, `covers_optimal`, and `optimalRadius_<n>` via
   `DiskCovering/N<n>.lean`, and registers its public theorems in
   `DiskCovering/Results.lean` with matching entries in `data/`. Cases must
   never import one another.
2. **Additive shared layers**: keep the seven shared layers (`Basic`, `Exact`,
   `Combinatorics`, `Geometry`, `Energy`, `Certificate`, `Proof`) acyclic and
   backwards-compatible. Keep case-specific helpers inside `DiskCovering/N<n>/`,
   and prefer additive files over altering shared lemmas used by existing cases.
3. **Bounded-resource buildability**: a case is complete only when it builds
   reliably within practical time and memory limits under the pinned Lean
   4.36.0 toolchain, without oversized modules or runaway build times.
4. **Pure-`Init` native kernels**: precompiled `[[lean_lib]]` kernels
   (`precompileModules = true`) in `lakefile.toml` must live at
   `DiskCovering/N<n>/Lower/NativeKernel.lean` with library name `N<n>Native`,
   zero `DiskCovering` or `Mathlib` imports, and exact arithmetic only (no
   `Float`, `@[extern]`, or `unsafe`), linked by kernel-checked `private`
   equivalence lemmas.
5. **Uniform numerical exports**: non-rational radii use a 20-decimal-place
   1-ULP closed enclosure across `Root/RadiusBounds.lean`, `Results.lean`, and
   `data/radii.json`; coordinates in `data/configurations/nXX.json` use 20
   decimal places (checked by `scripts/check_results_consistency.py`).

## Required checks

Run from the repository root with the pinned Lean 4.36.0 toolchain:

```sh
lake exe cache get
lake --wfail build DiskCovering.<Target>
python3 -B scripts/audit_axioms.py --cases <n>   # or without --cases for all registered cases
python3 -B scripts/check_results_consistency.py
python3 -B scripts/check_public_style.py --all
```

Every module must compile with `--wfail`, introduce no `sorry`, custom `axiom`,
`Float`, cross-case import, or disabled linter options, and pass
`scripts/audit_axioms.py`.
