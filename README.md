# Optimal coverings of the unit disk

This Lean 4.36.0 library formalizes the smallest radius `r` for which `n` congruent closed disks of radius `r` cover the closed unit disk in `ℝ²` (`DiskCovering.optimalRadius n`, defined in [Basic.lean](DiskCovering/Basic.lean)). Each registered case provides explicit centers attaining the infimum, an unconditional theorem `optimalRadius n = radius`, and a certified 20-decimal enclosure.

- **Report & configuration atlas**: [docs/disk-covering-lean.pdf](docs/disk-covering-lean.pdf) (proof architecture, results table, configuration gallery, build timings, literature background, and per-case plates)
- **Public theorem index**: [DiskCovering/Results.lean](DiskCovering/Results.lean) — **verified for `n = 1–30`**
- **Machine-readable exports**: [data/radii.json](data/radii.json) and [data/configurations/](data/configurations/), plus [data/build_times.json](data/build_times.json)

## Interface and layout

Cases share a common library and never import one another. Each can be built and audited independently. [Results.lean](DiskCovering/Results.lean) exports three theorems per case, `optimalRadius_<n>_bounds`, `optimalRadius_<n>_attained`, and `covers_<n>_optimal`. Cases with a closed form also export `optimalRadius_<n>_value`.

The case facade exports `N<n>.radius_pos`, `N<n>.radius_bounds`, `N<n>.covers_optimal`, and `N<n>.optimalRadius_<n>` with the radius and centers. `Upper/Cover.lean` owns the cover proof. `Completion.lean` combines it with the internally imported `Lower.no_strict_cover`. See [CONTRIBUTING.md](CONTRIBUTING.md) for the module contract and validation commands.

## Trust boundary and scope

- **Scope**. Centers may lie anywhere in the plane. Each case proves optimality and attainment by `N<n>.centers`. Uniqueness up to isometry is outside the theorem.
- **Axioms and trusted computation**. Proofs check in Lean 4.36.0 using `propext`, `Classical.choice`, `Quot.sound`, and audited `native_decide` axioms (`0 sorry`, `0` custom axioms). Shared pure-`Init` decoders and checkers (`SharedNative`: `CompactStream`, `HermitianSchurNative`) and heavy-case kernels (`DiskCovering/N<n>/Lower/NativeKernel.lean` via [lakefile.toml](lakefile.toml)) precompile cleanly and are linked by kernel-checked equivalence lemmas.
- **Verification**. The [Lean auditor](scripts/audit_axioms.lean) checks each case’s private proof dependencies and the combined public interface. The Python checks cover source layout, imports, theorem signatures, and agreement between the published radius bounds and Lean. They also check the exported densities and boundary anchors for consistency.

## Reproduction

From the repository root, use the pinned Lean 4.36.0 toolchain and Python 3.11 or later.

```sh
lake exe cache get
lake --wfail build DiskCovering
python3 -B scripts/audit_axioms.py
python3 -B scripts/check_results_consistency.py
python3 -B scripts/check_public_style.py --all
```

For one case, use the [single-case commands](CONTRIBUTING.md#required-checks). GitHub CI runs the Python static checks. The [release timings](data/build_times.json) cover a clean build with the Mathlib cache in place. See the [build profile](data/build_profile/) for individual modules and the [report instructions](docs/README.md) to rebuild the PDF.

## Attribution and license

Proof exploration, certificate engineering, and formalization were developed with the assistance of AI coding agents under human direction and review; soundness rests on the Lean 4.36.0 kernel, compiler/runtime (for audited `native_decide`), and `scripts/audit_axioms.py`. Prior mathematical literature and related work are credited in [docs/disk-covering-lean.pdf](docs/disk-covering-lean.pdf).

Licensed under [Apache-2.0](LICENSE) (see [CITATION.cff](CITATION.cff) and [CONTRIBUTING.md](CONTRIBUTING.md)). Maintained by Yixuan Ma.
