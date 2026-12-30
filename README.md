# Optimal coverings of the unit disk

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25151850.svg)](https://doi.org/10.5281/zenodo.25151850)

This Lean 4.36.0 library formalizes the smallest radius `r` for which `n` congruent closed disks of radius `r` cover the closed unit disk in `ℝ²` (`DiskCovering.optimalRadius n`, defined in [Basic.lean](DiskCovering/Basic.lean)). Each registered case provides explicit centers attaining the infimum, an unconditional theorem `optimalRadius n = radius`, and a certified 20-decimal enclosure.

- **Report & configuration atlas**: [docs/disk-covering-lean.pdf](docs/disk-covering-lean.pdf) (proof architecture, results table, configuration gallery, build measurements, literature background, and per-case plates)
- **Public theorem index**: [DiskCovering/Results.lean](DiskCovering/Results.lean) — **verified for `n = 1–30`**
- **Machine-readable exports**: [data/radii.json](data/radii.json) (20-decimal radius intervals and rounded radii) and [data/configurations/](data/configurations/) (20-decimal rounded center exports), plus [data/build_times.json](data/build_times.json)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/configurations-gallery-dark.svg">
  <img alt="Representative optimal unit-disk coverings for n = 1–30 at uniform scale" src="docs/figures/configurations-gallery-light.svg" width="100%">
</picture>

## Interface and layout

Cases share a common library and never import one another, so each case can be built and audited independently. [Results.lean](DiskCovering/Results.lean) exports three theorems per case: `optimalRadius_<n>_bounds`, `optimalRadius_<n>_attained`, and `covers_<n>_optimal`. Cases with a closed form also export `optimalRadius_<n>_value`.

Each case facade exports `N<n>.radius_pos`, `N<n>.radius_bounds`, `N<n>.covers_optimal`, and `N<n>.optimalRadius_<n>` together with the radius and centers. `Upper/Cover.lean` owns the cover proof, and `Completion.lean` combines it with the internally imported `Lower.no_strict_cover`. See [CONTRIBUTING.md](CONTRIBUTING.md) for the module contract and validation commands.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/source-footprint-dark.svg">
  <img alt="Proportional concentric-disk chart of Lean source bytes by case for N1–N30" src="docs/figures/source-footprint-light.svg" width="100%">
</picture>

Source footprint separates proof and checker modules from certificate data and numbered shards using [scripts/repo_stats.py](scripts/repo_stats.py); for compile cost, see [data/build_profile/](data/build_profile/). The formalizations grew incrementally across cases, so newer reductions and tighter encodings are not yet shared uniformly—module counts, source sizes, and build times vary substantially from case to case and remain open to further compression.

## Trust boundary and scope

- **Scope**. Centers may lie anywhere in the plane. Each case proves optimality and attainment by `N<n>.centers`. Uniqueness up to isometry is outside the theorem.
- **Source of truth and exports**. Lean source files are the sole exact mathematical source of truth. The 20-decimal JSON files under [data/radii.json](data/radii.json) and [data/configurations/](data/configurations/) are derived exports for inspection and do not enter the proof trust chain. Lean proves coverage for the exact centers; rounding the coordinates can leave gaps even at the upper endpoint of the certified radius interval.
- **Axioms and trusted computation**. Proofs check in Lean 4.36.0 using `propext`, `Classical.choice`, `Quot.sound`, and audited `native_decide` axioms (`0 sorry`, `0` custom axioms). Shared pure-`Init` decoders and checkers (`SharedNative`: `CompactStream`, `HermitianSchurNative`) and heavy-case kernels (`DiskCovering/N<n>/Lower/NativeKernel.lean` via [lakefile.toml](lakefile.toml)) precompile cleanly and are linked by kernel-checked equivalence lemmas.
- **Verification**. The [Lean auditor](scripts/audit_axioms.lean) checks each case’s private proof dependencies and the combined public interface. Python checks cover source layout, imports, theorem signatures, reproducibility of the README figures, and [scripts/check_results_consistency.py](scripts/check_results_consistency.py), which checks exported radii, formulas, and theorems against the Lean facades along with schema, combinatorial metadata, and interval necessary-condition consistency for density, triple interior contacts, and boundary anchors (not an independent proof of exact covering).

## Reproduction

From the repository root, use the pinned Lean 4.36.0 toolchain and Python 3.11 or later.

```sh
lake exe cache get
lake --wfail build DiskCovering
python3 -B scripts/audit_axioms.py
python3 -B scripts/check_results_consistency.py
python3 -B scripts/check_public_style.py --all
python3 -B scripts/gen_readme_figures.py --check
```

For one case, use the [single-case commands](CONTRIBUTING.md#required-checks). GitHub CI runs the Python static checks together with a lightweight Lean smoke build and axiom audit (`N1`–`N4`, `N7`, plus a small `SharedNative` / `native_decide` check). Build measurements are recorded in [data/build_times.json](data/build_times.json) and [data/build_profile/](data/build_profile/) with their baseline date and machine metadata. See [docs/README.md](docs/README.md) to rebuild the PDF and run `python3 -B scripts/gen_readme_figures.py` to regenerate the figures above.

## Attribution and license

Proof exploration, certificate engineering, and formalization were developed with the assistance of AI coding agents under human direction and review; soundness rests on the Lean 4.36.0 kernel, compiler/runtime (for audited `native_decide`), and `scripts/audit_axioms.py`. Prior mathematical literature and related work are credited in [docs/disk-covering-lean.pdf](docs/disk-covering-lean.pdf).

Licensed under [Apache-2.0](LICENSE) (see [CITATION.cff](CITATION.cff) and [CONTRIBUTING.md](CONTRIBUTING.md)). Maintained by [Yixuan Ma](https://orcid.org/0009-0003-8064-8666).
