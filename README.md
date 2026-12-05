# Optimal coverings of the unit disk

This Lean 4.36.0 library formalizes the smallest radius `r` for which `n`
congruent closed disks of radius `r` cover the closed unit disk in `ℝ²`
(`DiskCovering.optimalRadius n`, defined in [Basic.lean](DiskCovering/Basic.lean)).
Each registered case provides explicit centers attaining the infimum, an
unconditional theorem `optimalRadius n = radius`, and a certified 20-decimal
enclosure.

- **Report & configuration atlas**: [docs/disk-covering-lean.pdf](docs/disk-covering-lean.pdf)
  (proof architecture, results table, configuration gallery, build benchmarks,
  literature background, and per-case plates)
- **Public theorem index**: [DiskCovering/Results.lean](DiskCovering/Results.lean)
  — currently **verified for `n = 1–27`** (`n = 28–33` awaiting public staging)
- **Machine-readable data**: [data/radii.json](data/radii.json),
  [data/configurations/](data/configurations/), and
  [data/build_times.json](data/build_times.json)

## Interface and layout

Every registered case `DiskCovering.N<n>` is self-contained over the shared
layers (cases never import one another, so any case can be built and audited
independently) and exposes four uniform theorems in
[Results.lean](DiskCovering/Results.lean): `optimalRadius_<n>_bounds`,
`optimalRadius_<n>_attained`, `covers_<n>_optimal`, and (for closed-form cases)
`optimalRadius_<n>_value`.

## Trust boundary and scope

- **Unconstrained model, no uniqueness claim**: centers in `Fin n → Point` are
  unconstrained; each theorem certifies `optimalRadius n` and attainment by
  `N<n>.centers`, not uniqueness of the optimal cover up to isometry.
- **Standard axioms only**: proofs check in Lean 4.36.0 using `propext`,
  `Classical.choice`, `Quot.sound`, and audited `native_decide` axioms
  (`0 sorry`, `0` custom axioms). Heavy cases precompile pure-`Init` exact
  kernels (`DiskCovering/N<n>/Lower/NativeKernel.lean` via
  [lakefile.toml](lakefile.toml)) linked by kernel-checked equivalence lemmas.
- **Automated audits**: `scripts/audit_axioms.py` inspects every case's
  `.olean.private` closure in an isolated process (verifying every
  `native_decide` span, closed `Decidable.decide ... = true` type, same-module
  owner, and case import isolation); `scripts/check_public_style.py` enforces
  no `Float`, no disabled linter options, and uniform module boundaries.

## Reproduction

From the repository root with the pinned Lean 4.36.0 toolchain:

```sh
lake exe cache get
lake --wfail build DiskCovering          # or DiskCovering.N<n> for a single case
python3 -B scripts/audit_axioms.py       # or --cases <n>
python3 -B scripts/check_results_consistency.py
python3 -B scripts/check_public_style.py --all
```

Clean single-pass per-case timings and memory usage are recorded in
[data/build_times.json](data/build_times.json) and summarized in the
[report](docs/disk-covering-lean.pdf).

## Attribution and license

Proof exploration, certificate engineering, and formalization were developed
with the assistance of AI coding agents under human direction and review;
soundness rests on the Lean 4.36.0 kernel, compiler/runtime (for audited
`native_decide`), and `scripts/audit_axioms.py`.
Prior mathematical literature (classical results through `n = 10`, public
computer-assisted proofs for `n = 11–20`, and benchmark conjectures beyond
`n = 20`) is credited in full in [docs/disk-covering-lean.pdf](docs/disk-covering-lean.pdf).

Licensed under [Apache-2.0](LICENSE) (see [CITATION.cff](CITATION.cff) and
[CONTRIBUTING.md](CONTRIBUTING.md)). Maintained by Yixuan Ma.
