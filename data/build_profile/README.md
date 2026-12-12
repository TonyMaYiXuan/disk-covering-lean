# Build profile

The release build starts with the Mathlib cache and a clean project build directory. It builds the cases in increasing order, then `DiskCovering` for the public theorem index and library entry point. Each shared module is charged to the first case that builds it.

| File | What it records |
|---|---|
| `walls.csv` | One row per Lake invocation. `target`, elapsed seconds (`wall_s`), user + system CPU seconds (`cpu_s`), peak machine-wide memory (`peak_used_mib`, Linux only), and `exit`. |
| `modules.csv` | Lake’s `wall_s` per module, sampled `cpu_s` and peak resident memory (`peak_mib`). Native compile and link jobs (`:c.o`, `:shared`) contribute to build time and are excluded from module counts. |
| `run.json` | Machine, Lean version, thread setting, date, and the final command and exit code. |

The report sums wall and CPU seconds over the same rows in `walls.csv` and takes the highest machine-wide memory reading. Each case uses the rows for its own target. On a resumed build, command times add up and the latest row for each module wins.

Use `modules.csv` to find slow modules. Module builds overlap. CPU and memory samples are taken every 0.2 seconds and may be blank for short jobs. The `shared` group in `build_times.json` covers modules outside `DiskCovering.N<n>`, including the two public entry points.

## Local measurements

To profile a single case, run a command like this from the repository root.

```sh
python3 -B scripts/bench_build.py -- lake --wfail build DiskCovering.N10
```

Each invocation appends to `.lake/build_profile/`. Keep that directory to resume a run. Move it aside before starting an independent measurement. Lake output goes to `.lake/bench_build.log`.

## Release measurements

For a new profile, start with empty `.lake/build` and `.lake/build_profile` directories and the Mathlib cache in place. Run the cases in order, then build the library entry point. The following commands cover cases 1–30.

```sh
(
  set -e
  for n in $(seq 1 30); do
    python3 -B scripts/bench_build.py -- lake --wfail build "DiskCovering.N$n"
  done
  python3 -B scripts/bench_build.py
)
```

The maintainer selects a complete run and copies its `walls.csv`, `modules.csv`, and `run.json` into `data/build_profile/`. To regenerate [build_times.json](../build_times.json) from the published files, run

```sh
python3 -B scripts/bench_build.py --summarize
```
