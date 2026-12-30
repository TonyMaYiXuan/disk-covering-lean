#!/usr/bin/env python3
"""Build docs/disk-covering-lean.pdf using LuaLaTeX and live repository data."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

DOCS = Path(__file__).resolve().parent
ROOT = DOCS.parent
SCRIPTS = ROOT / "scripts"
DATA = ROOT / "data"
OUTPUT = DOCS / "disk-covering-lean.pdf"
LUALATEX = Path(shutil.which("lualatex") or "/Library/TeX/texbin/lualatex")

sys.path.insert(0, str(SCRIPTS))
import bench_build  # noqa: E402
import repo_stats  # noqa: E402


def verified_case_numbers():
    rows = json.loads((DATA / "radii.json").read_text(encoding="utf-8"))["cases"]
    return sorted(row["n"] for row in rows if row.get("lean_status", {}).get("status") == "verified")


def verified_shared_closure(cases):
    """Return relative paths under DiskCovering/ of Shared modules transitively imported by verified cases."""
    dc = ROOT / "DiskCovering"
    imp_re = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?(DiskCovering\.[^\s]+)", re.M)
    visited = set()
    stack = [f"DiskCovering.N{n}" for n in cases]
    while stack:
        mod = stack.pop()
        if mod in visited:
            continue
        visited.add(mod)
        parts = mod.split(".")[1:]
        p = dc.joinpath(*parts).with_suffix(".lean")
        if p.is_file():
            for dep in imp_re.findall(p.read_text(encoding="utf-8", errors="ignore")):
                if dep not in visited:
                    stack.append(dep)
    shared = set()
    for mod in visited:
        parts = mod.split(".")[1:]
        if not parts:
            continue
        if parts[0] in ("Basic", "Exact", "Combinatorics", "Geometry", "Energy", "Proof"):
            p = dc.joinpath(*parts).with_suffix(".lean")
            if p.is_file():
                shared.add(p)
    return shared


def citation_field(field: str) -> str:
    text = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    m = re.search(rf'^{re.escape(field)}:\s*["\']?([^"\'\s#]+)["\']?', text, re.M)
    if not m:
        raise RuntimeError(f"CITATION.cff is missing a {field} field")
    return m.group(1)


def citation_version() -> str:
    return citation_field("version")


def citation_date() -> str:
    return citation_field("date-released")


def toolchain_version() -> str:
    text = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    m = re.search(r":v?([^\s:]+)\Z", text)
    return m.group(1) if m else text


def live_module_names(cases, shared_used):
    """Return exact Lean module names for Top + verified Shared closure + verified N<n> cases."""
    mods = set()
    for p in (ROOT / "DiskCovering.lean", ROOT / "DiskCovering" / "Results.lean"):
        if p.is_file():
            mods.add(".".join(p.relative_to(ROOT).with_suffix("").parts))
    for p in shared_used:
        mods.add(".".join(p.relative_to(ROOT).with_suffix("").parts))
    dc = ROOT / "DiskCovering"
    for n in cases:
        facade = dc / f"N{n}.lean"
        if facade.is_file():
            mods.add(f"DiskCovering.N{n}")
        case_dir = dc / f"N{n}"
        if case_dir.is_dir():
            for p in case_dir.rglob("*.lean"):
                mods.add(".".join(p.relative_to(ROOT).with_suffix("").parts))
    return mods


def check_build_times_coherence(cases, stats, shared_used=None):
    """Compare live module set, Lean version, and profile metadata against build_times.json."""
    bt_path = DATA / "build_times.json"
    if not bt_path.is_file():
        return {"present": False, "stale": False, "baseline_date": None, "mismatched_cases": [], "issues": []}

    if shared_used is None:
        shared_used = verified_shared_closure(cases)

    bt = json.loads(bt_path.read_text(encoding="utf-8"))
    groups = stats["groups"]
    issues = []
    mismatched_cases = []

    shared_live = groups["Shared"]["files"] + groups["Top"]["files"]
    shared_rec = bt.get("shared", {}).get("modules")
    if shared_rec != shared_live:
        issues.append(f"Shared+Top: live={shared_live}, build_times={shared_rec}")

    bt_cases = bt.get("cases") or {}
    verified_keys = set()
    recorded_total = shared_rec if isinstance(shared_rec, int) else 0
    for n in cases:
        k = str(n)
        verified_keys.add(k)
        live = groups[f"N{n}"]["files"]
        rec = (bt_cases.get(k) or {}).get("modules")
        if isinstance(rec, int):
            recorded_total += rec
        if rec != live:
            mismatched_cases.append(n)
            issues.append(f"N{n}: live={live}, build_times={rec}")

    extras = sorted((k for k in bt_cases if k not in verified_keys), key=lambda x: int(x) if x.isdigit() else 0)
    if extras:
        issues.append(f"extra build_times cases: {', '.join(extras)}")

    profile_dir = DATA / "build_profile"
    live_mods = live_module_names(cases, shared_used)
    expected_bt, profile_issues = bench_build.validate_and_compute_summary(
        published=profile_dir,
        expected_cases=cases,
        root=ROOT,
        allow_source_drift=False,
    )
    issues.extend(f"data/build_profile: {msg}" for msg in profile_issues)

    expected_lean = toolchain_version()
    bt_lean = bt.get("lean_version")
    if bt_lean is not None and bt_lean != expected_lean:
        issues.append(f"build_times.json lean_version={bt_lean!r} != lean-toolchain {expected_lean!r}")

    if expected_bt is not None and bt != expected_bt:
        diff_keys = sorted(
            k for k in set(bt) | set(expected_bt) if bt.get(k) != expected_bt.get(k)
        )
        issues.append(
            "data/build_times.json differs from data/build_profile summary on key(s): "
            + ", ".join(diff_keys)
        )

    modules_csv = profile_dir / "modules.csv"
    if modules_csv.is_file():
        with modules_csv.open("r", encoding="utf-8", newline="") as f:
            unique_mods = {
                row["module"]
                for row in csv.DictReader(f)
                if row.get("module") and ":" not in row["module"]
            }
        if unique_mods != live_mods and not any("module set mismatch" in i for i in issues):
            issues.append(
                f"data/build_profile/modules.csv vs verified live closure: "
                f"csv={len(unique_mods)}, live={len(live_mods)}"
            )
        if len(unique_mods) != recorded_total:
            issues.append(
                f"data/build_profile/modules.csv vs build_times.json: "
                f"csv={len(unique_mods)}, build_times={recorded_total}"
            )

    return {
        "present": True,
        "stale": bool(issues),
        "baseline_date": bt.get("date"),
        "mismatched_cases": mismatched_cases,
        "issues": issues,
    }


def collect_stats():
    cases = verified_case_numbers()
    groups, roles = repo_stats.collect()
    shared_used = verified_shared_closure(cases)

    # Recompute Shared strictly over modules transitively imported by verified cases,
    # and recompute Top over the 2 facade files (DiskCovering.lean + DiskCovering/Results.lean)
    # so Basic.lean is counted once (in Shared) and unverified case-only Shared files never leak in.
    shared_agg = repo_stats._empty_group()
    shared_dirs = {
        k: {"files": 0, "bytes": 0}
        for k in ("Basic", "Exact", "Combinatorics", "Geometry", "Energy", "Proof")
    }
    for f in sorted(shared_used):
        st = repo_stats.analyze_file(f)
        rel_parts = f.relative_to(ROOT / "DiskCovering").parts
        bucket = "Basic" if rel_parts[0] == "Basic.lean" else rel_parts[0]
        shared_dirs[bucket]["files"] += 1
        shared_dirs[bucket]["bytes"] += st["bytes"]
        shared_agg["files"] += 1
        shared_agg["oleans"] += st["has_olean"]
        shared_agg["bytes"] += st["bytes"]
        shared_agg["raw_lines"] += st["raw_lines"]
        shared_agg["code_lines"] += st["code_lines"]
        shared_agg["native_decide"] += st["native_decide"]
        shared_agg["decide_kernel"] += st["decide_kernel"]
        if st["role"] != "proof_logic":
            shared_agg["data_files"] += 1
            shared_agg["data_bytes"] += st["bytes"]
            shared_agg["data_code_lines"] += st["code_lines"]
        else:
            shared_agg["proof_files"] += 1
            shared_agg["proof_bytes"] += st["bytes"]
            shared_agg["proof_code_lines"] += st["code_lines"]

    top_agg = repo_stats._empty_group()
    for f in (ROOT / "DiskCovering.lean", ROOT / "DiskCovering" / "Results.lean"):
        if not f.is_file():
            continue
        st = repo_stats.analyze_file(f)
        top_agg["files"] += 1
        top_agg["oleans"] += st["has_olean"]
        top_agg["bytes"] += st["bytes"]
        top_agg["raw_lines"] += st["raw_lines"]
        top_agg["code_lines"] += st["code_lines"]
        top_agg["native_decide"] += st["native_decide"]
        top_agg["decide_kernel"] += st["decide_kernel"]
        top_agg["proof_files"] += 1
        top_agg["proof_bytes"] += st["bytes"]
        top_agg["proof_code_lines"] += st["code_lines"]

    groups_dict = dict(groups)
    groups_dict["Shared"] = shared_agg
    groups_dict["Top"] = top_agg
    return {
        "meta": {
            "version": citation_version(),
            "date": citation_date(),
        },
        "groups": groups_dict,
        "roles": dict(roles),
        "shared_dirs": shared_dirs,
    }


def count_verified():
    return len(verified_case_numbers())


def build(output_path=OUTPUT, allow_stale_timings=False, save_log=None):
    if not LUALATEX.is_file():
        raise RuntimeError(f"LuaLaTeX not found on PATH or at {LUALATEX}")

    cases = verified_case_numbers()
    verified_n = len(cases)
    stats = collect_stats()
    coherence = check_build_times_coherence(cases, stats, shared_used=verified_shared_closure(cases))

    if coherence["stale"]:
        detail = "; ".join(coherence["issues"])
        if not allow_stale_timings:
            raise RuntimeError(
                f"data/build_times.json does not match live DiskCovering/ module counts ({detail}). "
                "Re-benchmark data/build_profile/ and regenerate data/build_times.json, "
                "or pass --allow-stale-timings for a labeled preview build."
            )
        stats["meta"]["build_times_stale"] = True
        stats["meta"]["build_times_baseline_date"] = coherence["baseline_date"] or ""
        stats["meta"]["build_times_mismatched_cases"] = coherence["mismatched_cases"]
        print(f"Warning: --allow-stale-timings enabled ({detail})", file=sys.stderr)

    output_path = Path(output_path).resolve()
    output_path.parent.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="disk-covering-report-") as tmp:
        work = Path(tmp)
        shutil.copyfile(DOCS / "report.tex", work / "report.tex")
        shutil.copyfile(DOCS / "report.lua", work / "report.lua")
        stats_path = work / "repo_stats.json"
        stats_path.write_text(json.dumps(stats), encoding="utf-8")

        env = {
            **os.environ,
            "DC_REPO_ROOT": str(ROOT),
            "DC_STATS_JSON": str(stats_path),
            "SOURCE_DATE_EPOCH": "0",
            "FORCE_SOURCE_DATE": "1",
        }
        if coherence["stale"]:
            env["DC_ALLOW_STALE_TIMINGS"] = "1"
        else:
            env.pop("DC_ALLOW_STALE_TIMINGS", None)

        cmd = [
            str(LUALATEX),
            "-halt-on-error",
            "-interaction=nonstopmode",
            "-file-line-error",
            "-jobname=disk-covering-lean",
            "report.tex",
        ]
        for run in range(2):
            proc = subprocess.run(
                cmd, cwd=work, env=env, check=False, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if proc.returncode:
                tail = "\n".join(proc.stdout.splitlines()[-60:])
                raise RuntimeError(f"LuaLaTeX pass {run + 1} failed:\n{tail}")

        log_text = (work / "disk-covering-lean.log").read_text(encoding="utf-8", errors="replace")
        if save_log is not None:
            log_path = Path(save_log).resolve()
            log_path.parent.mkdir(parents=True, exist_ok=True)
            log_path.write_text(log_text, encoding="utf-8")

        missing_glyphs = [
            line for line in log_text.splitlines()
            if "Missing character:" in line
        ]
        if missing_glyphs:
            raise RuntimeError("Missing font glyph(s) detected:\n" + "\n".join(missing_glyphs))

        overfull = [
            line for line in log_text.splitlines()
            if line.startswith(("Overfull \\hbox", "Overfull \\vbox"))
        ]
        if overfull:
            raise RuntimeError("LaTeX box overflow detected:\n" + "\n".join(overfull))

        expected_pages = 6 + verified_n
        if not re.search(rf"Output written on disk-covering-lean\.pdf \({expected_pages} pages,", log_text):
            m = re.search(r"Output written on disk-covering-lean\.pdf \((\d+) pages,", log_text)
            got = m.group(1) if m else "unknown"
            raise RuntimeError(f"expected {expected_pages} PDF pages (6 front + {verified_n} plates), got {got}")

        shutil.copyfile(work / "disk-covering-lean.pdf", output_path)
        try:
            shown = output_path.relative_to(ROOT)
        except ValueError:
            shown = output_path
        stale_tag = " [stale-timings preview]" if coherence["stale"] else ""
        print(f"Wrote {shown} ({expected_pages} pages, {verified_n} verified Lean 4.36.0 cases){stale_tag}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output",
        type=Path,
        default=OUTPUT,
        help="destination PDF path (default: docs/disk-covering-lean.pdf)",
    )
    parser.add_argument(
        "--allow-stale-timings",
        action="store_true",
        help="allow building a labeled preview when data/build_times.json differs from live module counts",
    )
    parser.add_argument(
        "--save-log",
        type=Path,
        default=None,
        help="optional path to save the final LuaLaTeX log",
    )
    args = parser.parse_args()
    try:
        build(
            output_path=args.output,
            allow_stale_timings=args.allow_stale_timings,
            save_log=args.save_log,
        )
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        parser.exit(1, f"Report build failed: {error}\n")


if __name__ == "__main__":
    main()
