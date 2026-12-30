# Build profile

The release build starts with the Mathlib cache and a clean project build directory. It first prebuilds all `Shared` modules and `SharedNative` in a single `Shared` step, then builds `DiskCovering.N1` through `DiskCovering.N30` in increasing order (measuring each case without charging shared modules to `N1` or the first importer), and finally builds `DiskCovering` for the public theorem index and library entry point.

| File | What it records |
|---|---|
| `walls.csv` | One row per Lake invocation. `target` (`Shared`, `DiskCovering.N<n>`, or `DiskCovering`; override with `--target`), elapsed seconds (`wall_s`), user + system CPU seconds (`cpu_s`), optional peak machine-wide memory (`peak_used_mib`, recorded on Linux hosts and omitted on desktop hosts), and `exit`. |
| `modules.csv` | Lake’s `wall_s` per module, sampled `cpu_s` and per-process peak resident memory (`peak_mib`, `VmHWM` on Linux or sampled `ps` RSS on macOS). Only `lean` processes descended from the invoked `lake` process are sampled. Native compile and link jobs (`:c.o`, `:shared`) contribute to build time and are excluded from module counts. |
| `run.json` | Machine, Lean version, `lean_toolchain`, `lake_manifest_sha256`, `source_sha256`, `mode` (`clean` or `resumed`), `shared_native_built`, thread setting, date, and the final command and exit code. |

The report sums wall and CPU seconds over the rows in `walls.csv`. Each case uses its `DiskCovering.N<n>` row, and `shared.wall_sec` / `shared.cpu_sec` come from the `Shared` row. Clean runs reject duplicate target rows; pass `--resumed` when appending retries onto an existing profile so command times add up and the latest row for each module wins.

Use `modules.csv` to find slow modules. Module builds overlap. CPU and memory samples are taken every 0.2–0.5 seconds and may be blank for short jobs. The `shared` group's `modules` count in `build_times.json` covers all `Shared` and top-level modules (`DiskCovering.Basic`, `Combinatorics`, `Exact`, `Geometry`, `Energy`, `Proof`, `DiskCovering`, and `DiskCovering.Results`).

## Local measurements

To prebuild the shared layer or profile a single case from the repository root:

```sh
python3 -B scripts/bench_build.py --shared
python3 -B scripts/bench_build.py -- lake --wfail build DiskCovering.N10
```

Use `--target <LABEL>` when wrapping a multi-target Lake command so `walls.csv` records `<LABEL>` instead of the last argument. Each invocation appends to `.lake/build_profile/`. Keep that directory to continue a run (pass `--resumed` if retrying a failed target). Move it aside before starting an independent measurement. Lake output goes to `.lake/bench_build.log`.

## Release measurements

For a new clean profile, start with empty `.lake/build` and `.lake/build_profile` directories and the Mathlib cache in place. Run `--shared`, then the cases in order, then `DiskCovering`. The following commands cover cases 1–30.

```sh
(
  set -e
  python3 -B scripts/bench_build.py --shared
  for n in $(seq 1 30); do
    python3 -B scripts/bench_build.py -- lake --wfail build "DiskCovering.N$n"
  done
  python3 -B scripts/bench_build.py
)
```

The maintainer selects a complete run and copies its `walls.csv`, `modules.csv`, and `run.json` into `data/build_profile/`. To regenerate [build_times.json](../build_times.json) from the published files (verifying exact target set and stage order, `shared_native_built = true`, `mode`, clean uniqueness, exact Lean module-set equality, `lean-toolchain`, `lake_manifest_sha256`, and `source_sha256` unless `--allow-source-drift` is passed), run

```sh
python3 -B scripts/bench_build.py --summarize
```

`bench_build.py` also refuses to start a fresh `--shared` run over an existing `.lake/build_profile/` directory or to append a step after `source_sha256`, `lean-toolchain`, `lake-manifest.json`, or `LEAN_NUM_THREADS` has changed.
