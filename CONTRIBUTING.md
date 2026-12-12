# Contributing

Proofs and substantial Lean code are already in place for `n = 31–33`, with final formalization and performance tuning remaining. To collaborate on `n = 31–33`, email [tonymayixuan@gmail.com](mailto:tonymayixuan@gmail.com); contributions for `n > 33` are welcome.

Improvements to existing cases are welcome. For speedups, before-and-after timings on the same machine are helpful when available. The maintainer records release timings.

## Architecture and style invariants

The same requirements apply to all cases. CI runs the Python checks. The Lean build and compiled audit are separate [required checks](#required-checks). The [performance guidance](#performance-guidance) is advisory.

### Hard invariants

1. **Uniform public contract and case isolation**:
   - Each case has `Configuration.lean`, `Root/RadiusBounds.lean`, `Upper/Cover.lean`, `Lower/Bound.lean`, and `Completion.lean`.
   - `Upper/Cover.lean` declares `DiskCovering.N<n>.covers_optimal`. `Lower/Bound.lean` declares `DiskCovering.N<n>.Lower.no_strict_cover`. `Completion.lean` publicly imports the cover, privately imports the lower bound, and combines the two as `DiskCovering.N<n>.optimalRadius_<n>`.
   - `Configuration.lean` defines `radius` and `centers` for the same exact configuration. For an isolated root (`analytic_expression = null` in `data/radii.json`), export `root_exists_unique` from `Root/Isolation.lean`.
   - The facade exports `radius`, `centers`, `radius_pos`, `radius_bounds`, `covers_optimal`, and `optimalRadius_<n>`. Analytic cases also export `radius_eq`. Register every case in `DiskCovering/Results.lean`, `data/radii.json`, and `data/configurations/nXX.json`. For a new closed form, add its Lean and LaTeX spellings to `FORMULAS` in `scripts/check_results_consistency.py`.
   - Keep case imports and declarations within their own case or the shared layers. Use normal imports, explicit public definitions, and public lemmas for dependencies. The source checker and compiled audit forbid `import all`.
   - Keep other case tags such as `N5` or `N5Foo` out of namespaces, including prefixes of dotted declarations. A declaration name such as `N2Bound` is allowed.

2. **Soundness and Lean 4.36.0 compiler-safety bans**:
   - **Build and audit**. Start each module with `module` and use `lake --wfail build` for verification. [The Lean auditor](scripts/audit_axioms.lean) checks compiled declarations for `sorryAx`, custom axioms, `unsafe`, `@[extern]`, and `@[implemented_by]`. It checks each native decision axiom against its source span and proof owner. It also checks imports, case namespaces, native kernel placement, and the public contract, including `Completion` import visibility and the closed forms registered in `data/radii.json`.
   - **Source checks**. `scripts/check_public_style.py` checks LF line endings, layout, names, and namespaces. It screens for `sorry`, `admit`, custom `axiom`, `Float`, `unsafe`, `@[extern]`, `@[implemented_by]`, `#print axioms`, monolithic `import Mathlib`, `set_option linter.* false`, bare `open Classical` before `native_decide`, and `fin_cases ... <;> native_decide` fan-outs.
   - **Vector literals**. Keep `![...]` literals below 16 elements. Long `vecCons` chains can make elaboration and evaluation prohibitively slow in Lean 4.36.0. Use `Array` literals (`#[...]`), `CompactStream` decoders, or indexed `Fin` lookups instead.
   - **File size**. A `.lean` file above 5 MB fails CI by default (`--error-file-bytes`).

3. **Directory layout and shards**
   - `Lower/` level-1 directories use only the nine canonical mathematical layers (`Exact`, `Geometry`, `Energy`, `Combinatorics`, `Candidate`, `Classification`, `Minimality`, `Residual`, `Certificates`), `Assets/` (only when non-`.lean` assets are strictly needed), and optional `B<b>/` branch directories.
   - **Optional branches**. Cases such as `N24–N30` group proofs by outer boundary count in `Lower/B<b>/`. Within a branch, group by cap count (`K<k>/`) or geometric family (`Shell/`, `OneEar/`, `LongCells/`). Cases such as `N11–N23` use the canonical layers directly.
   - **Parallel verification**. Algorithmic speedups and parallel checks (`native_decide` or `decide +kernel`) are welcome. The following naming and layout rules apply to all shard families.
     * Two or more shards form a family. Place them in a dedicated subdirectory (`Checks/Part00`, `Blocks/Block000`, `Groups/Group00`) or a certificate bank (`Certificates/<Bank>/Part00`). Keep them out of broad layers, branch roots, and directories with ten or more unrelated logic files.
     * Use canonical zero-padded indices on both module stems and shard directories: 3 digits for `Block000` when a directory has `< 1000` blocks (indices `< 1000`), 4 digits for `>= 1000`; at least 2 digits for `Part00`, `Group00`, `Band00`, `Branch00`, `Shard00`, `Chunk00`, `Slice00`, `Batch00`, `Case00`, `Row00`, `Prefix00`, `Front00`, and any 0-indexed shard family (no 0-indexed single-digit suffix or infix series such as `Data0..1` or `Foo0Data..`).
     * Name modules and directories by mathematical role. The checker rejects placeholder or split names (`*S0..S9`, `Block001a`, `Helper00`, `*Hub`), process or version names (`Stage*`, `Legacy`, `Round*`, `Cloud*`, `B17Actual`, `K10V2`), spelled-out cardinal directories inside `B<b>/` (`Eight/`, `Nine/`; use `K<k>/`), smashed names, and duplicate directory segments.
     * Keep the tree direct: no 0-file pass-through directories, no 1-file wrapper directories outside `Lower/<Layer>/`, no stale case-number suffixes, no parent name repeated as a prefix on direct children of `Root/`, `Upper/`, `Lower/`, `B<b>/` or `K<k>/`, no nested `Classification`/`Residual`/`Lower`/`Upper` inside `B<b>/`, no `Lower/<Bucket>` name collisions inside `B<b>/`, and no orphan `.lean` file unreachable from `DiskCovering/N<n>.lean`.
     * Run `python3 -B scripts/check_public_style.py --all` to locate layout violations.

4. **Namespace alignment** (enforced by default):
   - **Public exports** (`DiskCovering/N<n>.lean` and the case entrypoints `Configuration.lean`, `Completion.lean`, `Root/RadiusBounds.lean`, `Upper/Cover.lean`, `Lower/Bound.lean`) use the `DiskCovering.N<n>` entrypoint contract above. The lower-bound namespace is `DiskCovering.N<n>.Lower`.
   - **Internal case modules** (`DiskCovering/N<n>/<DirPath>/<File>.lean`) open a top-level namespace matching `DiskCovering.N<n>.<DirPath>`. Each top-level namespace must use this prefix. Sub-namespaces are welcome.
   - **Shared modules** (`DiskCovering/<DirPath>/<File>.lean`) follow the same rule with prefix `DiskCovering.<DirPath>`.

5. **Acyclic shared layers and pure-`Init` native kernels**:
   - Keep shared dependencies acyclic. Both `Combinatorics` and `Exact` may depend on `Basic` only within the project. `Geometry` may use all three. Both `Energy` and `Proof` may use those four layers. Shared code must be backwards-compatible and free of `set_option maxHeartbeats 0`. In case modules, reserve that setting for irreducibly long checks. Prefer additive shared modules over modifying lemmas relied on by existing cases. Keep shared code and comments independent of particular cases and branches (`N<k>`, `B<b>`).
   - Precompiled `[[lean_lib]]` kernels (`precompileModules = true`) in `lakefile.toml` are permitted either as per-case `DiskCovering/N<n>/Lower/NativeKernel.lean` (`N<n>Native`) or as the single shared library `SharedNative` (for universal shared decoders/kernels such as `CompactStream` and `HermitianSchurNative`), always with zero `DiskCovering` or `Mathlib` imports and exact arithmetic only, linked by kernel-proved equivalence bridges. A per-case kernel opens `namespace DiskCovering.N<n>.Lower.NativeKernel`.

6. **Uniform numerical exports**:
   - Non-rational radii use a 20-decimal-place 1-ULP closed enclosure across `Root/RadiusBounds.lean`, `Results.lean`, and `data/radii.json`; coordinates in `data/configurations/nXX.json` use 20 decimal places (checked by `scripts/check_results_consistency.py`).

### Health and quality guardrails

CI warns at the following thresholds by default.

- **File size**. Files above 1 MB trigger a warning (`--warn-file-bytes`). Consider packing large generated tables with `CompactStream`. The 5 MB error threshold applies separately.
- **Small files**. A directory with at least 50 Lean files, median size below 5 KB, and no `decide` or `native_decide` sites triggers a warning. Check whether related tables can share a module. Adjust the thresholds with `--shard-dir-min-files` and `--shard-dir-max-median-bytes`.
- **Import hygiene**. The checker warns when a single file exceeds 100 imports (`--max-imports`) or when a module under `Lower/B<b>/` has a non-public `meta import` of `Lower/B<b2>/` (`b2 != b`) that is not backed by a branch-local `B<b>`/`B<b2>` `public import` chain.

Prefer self-contained Lean payloads such as `CompactStream` when practical. External assets belong in `Lower/Assets/`.

## Performance guidance

Write geometric predicates and soundness theorems in a clear mathematical form, such as `Finset` sums or recursive tree walks. A faster evaluator can use sparse integer arrays, incremental searches, or precomputed tables. Prove in Lean that it agrees with the specification. See [LedgerFast](DiskCovering/N30/Lower/B17/Base16/LedgerFast.lean), [FastScan](DiskCovering/N30/Lower/B18/K10/FastScan.lean), [OneEarFast](DiskCovering/N30/Lower/B18/K10/OneEarFast.lean), and [FastMesh](DiskCovering/N30/Lower/B18/K10/FastMesh.lean).

When profiling, try both a typical input and a slow one. Compare the same build target under the same cache conditions. The [module profile](data/build_profile/) can help locate expensive checks.

1. **Reduce the work.** Look for a bound that removes whole branches. Check what the inferred `Decidable` instance enumerates. For a small collection of subsets, `Finset.checkAll` can visit just the listed subsets and avoid enumerating the entire power set. See [CurvatureTiles](DiskCovering/N30/Lower/B17/Curvature/CurvatureTiles.lean).
2. **Keep repeated work out of the loop.** Decode payloads and build lookup tables once. Use arrays for indexed access, parameterize soundness lemmas to avoid unfolding large tables, and use `@[csimp]` with a proved equality where appropriate.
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
