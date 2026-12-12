# Report & Configuration Atlas (`docs/`)

`disk-covering-lean.pdf` is generated directly from:

- `../data/radii.json` and `../data/configurations/nXX.json` (filtered strictly to cases with `lean_status.status == "verified"`, aligned with `../DiskCovering/Results.lean` and `../DiskCovering/N<n>/Root/RadiusBounds.lean`),
- `../data/build_times.json` (per-case timings from one consecutive clean build),
- live module and proof/certificate statistics collected by `../scripts/repo_stats.py`.

## Build

Requires LuaLaTeX (`Latin Modern Roman/Sans/Mono/Math`, `DejaVuSansMono`, `pgfplots`, `tcolorbox`):

```sh
python3 -B docs/build_pdf.py
```

Intermediate TeX files are written in a temporary directory; only `docs/disk-covering-lean.pdf` is updated in place.
