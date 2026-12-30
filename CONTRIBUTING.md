# Contributing

Proofs and substantial Lean code are already in place for `n = 31–33`, with final formalization and performance tuning remaining. To collaborate on `n = 31–33`, email [tonymayixuan@gmail.com](mailto:tonymayixuan@gmail.com); contributions for `n > 33` are welcome.

Improvements to existing cases are welcome. For speedups, before-and-after timings on the same machine are helpful when available. The maintainer records release timings.

## Architecture and style invariants

The same requirements apply to all cases. CI runs the Python checks. The Lean build and compiled audit are separate [required checks](#required-checks). The [performance guidance](#performance-guidance) is advisory.

### Hard invariants

1. **Uniform public contract and case isolation**:
   - Each case has `Configuration.lean`, `Root/RadiusBounds.lean`, `Upper/Cover.lean`, `Lower/Bound.lean`, and `Completion.lean`.
   - `Upper/Cover.lean` declares `DiskCovering.N<n>.covers_optimal`. `Lower/Bound.lean` declares `DiskCovering.N<n>.Lower.no_strict_cover`. `Completion.lean` publicly imports the cover, privately imports the lower bound, and combines the two as `DiskCovering.N<n>.optimalRadius_<n>`.
   - `Configuration.lean` defines `radius` and `centers` for the same exact configuration. For an isolated root (`analytic_expression = null` in `data/radii.json`), export `root_exists_unique` from `Root/Isolation.lean` and re-export it through the case facade so it is publicly visible via `import DiskCovering`.
   - The facade exports `radius`, `centers`, `radius_pos`, `radius_bounds`, `covers_optimal`, and `optimalRadius_<n>`. Analytic cases also export `radius_eq`. Register every case in `DiskCovering/Results.lean`, `data/radii.json`, and `data/configurations/nXX.json`. For a new closed form, add its Lean and LaTeX spellings to `FORMULAS` in `scripts/check_results_consistency.py`.
   - Keep case imports and declarations within their own case or the shared layers. Use normal imports, explicit public definitions, and public lemmas for dependencies. The source checker and compiled audit forbid `import all`.
   - Keep other case tags such as `N5` or `N5Foo` out of namespaces, including prefixes of dotted declarations. A declaration name such as `N2Bound` is allowed.

2. **Soundness and Lean 4.36.0 compiler-safety bans**:
   - **Build and audit**. Start each module with `module` and use `lake --wfail build` for verification. [The Lean auditor](scripts/audit_axioms.lean) checks compiled declarations for `sorryAx`, custom axioms, `unsafe`, `@[extern]`, and `@[implemented_by]`. It checks each native decision axiom against its source span and proof owner. It also checks imports, case namespaces, native kernel placement, and the public contract, including `Completion` import visibility and the closed forms registered in `data/radii.json`.
   - **Source checks**. `scripts/check_public_style.py` checks LF line endings, layout, names, namespaces, and comment hygiene. It screens for `sorry`, `admit`, custom `axiom`, `Float`, `unsafe`, `@[extern]`, `@[implemented_by]`, `#print axioms`, monolithic `import Mathlib`, `set_option linter.* false`, bare `open Classical` before `native_decide`, and `fin_cases ... <;> native_decide` fan-outs.
   - **Vector literals**. Keep `![...]` literals below 16 elements. Long `vecCons` chains can make elaboration and evaluation prohibitively slow in Lean 4.36.0. Use `Array` literals (`#[...]`), `CompactStream` decoders, or indexed `Fin` lookups instead.
   - **File size**. Any `.lean` file above 5 MB fails CI by default.

3. **Directory layout and shards**:
   - `Lower/` level-1 directories use only the nine canonical mathematical layers (`Exact`, `Geometry`, `Energy`, `Combinatorics`, `Candidate`, `Classification`, `Minimality`, `Residual`, `Certificates`), `Assets/` (only for non-`.lean` assets), and optional `B<b>/` branch directories.
   - **Optional branches**. Cases such as `N24–N29` group proofs by outer boundary count in `Lower/B<b>/` (and inside by `K<k>/` or geometric family). Cases such as `N11–N23, N30` use the canonical layers directly.
   - **Parallel shards**. Place families of two or more shards in a dedicated subdirectory (`Checks/Part00`, `Blocks/Block000`, `Groups/Group00`, or `Certificates/<Bank>/Part00`) with zero-padded indices (3+ digits for `Block000`, 2+ digits for `Part00`/`Group00`/etc.). Name modules and directories by mathematical role—no process, version, archive, or placeholder stems (`Stage*`, `Legacy`, `Round*`, `Cloud*`, `Archive`, `B17Actual`, `K10V2`, `Helper00`, `*Hub`), no empty/single-file wrapper directories, no repeated parent prefixes, and no orphan `.lean` files unreachable from `DiskCovering/N<n>.lean`. Run `python3 -B scripts/check_public_style.py --all` for exact layout diagnostics.

4. **Namespace alignment** (enforced by default):
   - **Public exports** (`DiskCovering/N<n>.lean` and the case entrypoints `Configuration.lean`, `Completion.lean`, `Root/RadiusBounds.lean`, `Upper/Cover.lean`, `Lower/Bound.lean`) use the `DiskCovering.N<n>` entrypoint contract above. The lower-bound namespace is `DiskCovering.N<n>.Lower`.
   - **Internal case modules** (`DiskCovering/N<n>/<DirPath>/<File>.lean`) open a top-level namespace matching `DiskCovering.N<n>.<DirPath>`. Each top-level namespace must use this prefix. Sub-namespaces are welcome.
   - **Shared modules** (`DiskCovering/<DirPath>/<File>.lean`) follow the same rule with prefix `DiskCovering.<DirPath>`.

5. **Acyclic shared layers and pure-`Init` native kernels**:
   - Keep shared dependencies acyclic. Both `Combinatorics` and `Exact` may depend on `Basic` only within the project. `Geometry` may use all three. Both `Energy` and `Proof` may use those four layers. Shared code must be backwards-compatible and free of `set_option maxHeartbeats 0`. In case modules, reserve that setting for irreducibly long checks. Prefer additive shared modules over modifying lemmas relied on by existing cases. Keep shared code and comments independent of particular cases and branches (`N<k>`, `B<b>`).
   - Precompiled `[[lean_lib]]` kernels (`precompileModules = true`) in `lakefile.toml` are permitted either as per-case `DiskCovering/N<n>/Lower/NativeKernel.lean` (`N<n>Native`, opening `namespace DiskCovering.N<n>.Lower.NativeKernel`) or as the single shared library `SharedNative` (`CompactStream`, `HermitianSchurNative`). Each precompiled library must stay self-contained—zero `DiskCovering` or `Mathlib` imports, exact arithmetic only, linked by kernel-proved equivalence bridges—so `SharedNative` edits never invalidate per-case kernels.

6. **Uniform numerical exports**:
   - Non-rational radii use a 20-decimal-place 1-ULP closed enclosure across `Root/RadiusBounds.lean`, `Results.lean`, and `data/radii.json`; coordinates and exact slack-disk bindings in `data/configurations/nXX.json` use 20 decimal places (checked by `scripts/check_results_consistency.py`).

### Health and quality guardrails

CI warns by default on the following (see `scripts/check_public_style.py --help` for threshold flags):

- **File size**. Files above 1 MB warn; consider packing large generated tables with `CompactStream`.
- **Small files**. Directories with at least 50 Lean files, median size below 5 KB, and no `decide` or `native_decide` sites warn.
- **Import hygiene**. Files exceeding 100 imports, or non-public cross-branch `meta import`s under `Lower/B<b>/` without a branch-local `public import` chain, warn.

## Performance guidance

Write geometric predicates and soundness theorems in a clear mathematical form, such as `Finset` sums or recursive tree walks. A faster evaluator can use sparse integer arrays, incremental searches, or precomputed tables. Prove in Lean that it agrees with the specification. See [FixedInterval](DiskCovering/N30/Lower/Exact/FixedInterval.lean), [FastSoundness](DiskCovering/N30/Lower/Residual/Oracles/FastSoundness.lean), [SectorVerifier](DiskCovering/N30/Lower/Residual/TwoDeep/SectorVerifier.lean), and [NativeFlowDuality](DiskCovering/N30/Lower/Residual/Bridges/NativeFlowDuality.lean).

When profiling, try both a typical input and a slow one. Compare the same build target under the same cache conditions. The [module profile](data/build_profile/) can help locate expensive checks.

1. **Reduce the work.** Look for a bound that removes whole branches. Check what the inferred `Decidable` instance enumerates. For a small collection of subsets, `Finset.checkAll` can visit just the listed subsets and avoid enumerating the entire power set. See [FinsetCheck](DiskCovering/Exact/Certificate/FinsetCheck.lean).
2. **Keep repeated work out of the loop.** Decode payloads and build lookup tables once. Use arrays for indexed access, parameterize soundness lemmas to avoid unfolding large tables (note that `attribute [local irreducible]` hides definitions from the elaborator but not from the kernel), and use `@[csimp]` with a proved equality where appropriate.
3. **Balance parallel checks by measured cost.** If one shard dominates the build, split that shard first. Equal row counts can hide very different runtimes. Keep shards in a dedicated directory as described above.
4. **Precompile a pure kernel** when interpreter overhead dominates. Use `SharedNative` or the case’s `Lower/NativeKernel.lean` with a kernel-checked bridge.

## Required checks

Run `lake exe cache get` once after checkout. For a single case, substitute its number for `10` below.

```sh
python3 -B scripts/fix_meta_imports.py --check 10
python3 -B scripts/check_public_style.py --case 10
lake --wfail build DiskCovering.N10
python3 -B scripts/audit_axioms.py --cases 10
python3 -B scripts/check_results_consistency.py
```

If the first command reports missing imports, run `python3 -B scripts/fix_meta_imports.py 10` and review the additions. For shared changes, check all affected cases. For the full library, follow [Reproduction](README.md#reproduction) and run the [CI checks](.github/workflows/ci.yml) across all cases.
