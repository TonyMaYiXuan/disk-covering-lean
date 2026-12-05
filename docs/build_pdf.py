#!/usr/bin/env python3
"""Build docs/disk-covering-lean.pdf using LuaLaTeX and live repository data."""

import argparse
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
import repo_stats  # noqa: E402


def verified_case_numbers():
    rows = json.loads((DATA / "radii.json").read_text(encoding="utf-8"))["cases"]
    return sorted(row["n"] for row in rows if row.get("lean_status", {}).get("status") == "verified")


def verified_shared_closure(cases):
    """Return relative paths under DiskCovering/ of Shared modules transitively imported by verified cases."""
    dc = ROOT / "DiskCovering"
    imp_re = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(DiskCovering\.[^\s]+)", re.M)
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
        if parts[0] in ("Basic", "Exact", "Combinatorics", "Geometry", "Energy", "Certificate", "Proof"):
            p = dc.joinpath(*parts).with_suffix(".lean")
            if p.is_file():
                shared.add(p)
    return shared


def analyze_file(path: Path) -> dict:
    raw = path.read_text(encoding="utf-8", errors="ignore")
    nbytes = path.stat().st_size
    raw_lines = raw.splitlines()
    cleaned = repo_stats.strip_comments(raw)
    code_lines = [l for l in cleaned.splitlines() if l.strip()]
    role = repo_stats.classify_file(path, cleaned, code_lines, nbytes)
    rel_root = path.relative_to(ROOT)
    has_olean = (repo_stats.BUILD_LEAN / rel_root.with_suffix(".olean")).is_file()
    return {
        "bytes": nbytes,
        "raw_lines": len(raw_lines),
        "code_lines": len(code_lines),
        "is_data": role != "proof_logic",
        "native_decide": len(repo_stats.NATIVE_RE.findall(cleaned)),
        "decide_kernel": len(repo_stats.KERNEL_DECIDE_RE.findall(cleaned)),
        "has_olean": int(has_olean),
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
        for k in ("Basic", "Exact", "Combinatorics", "Geometry", "Energy", "Certificate", "Proof")
    }
    for f in sorted(shared_used):
        st = analyze_file(f)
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
        if st["is_data"]:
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
        st = analyze_file(f)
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
        "groups": groups_dict,
        "roles": dict(roles),
        "shared_dirs": shared_dirs,
    }


def count_verified():
    return len(verified_case_numbers())


def build():
    if not LUALATEX.is_file():
        raise RuntimeError(f"LuaLaTeX not found on PATH or at {LUALATEX}")

    verified_n = count_verified()
    stats = collect_stats()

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

        log = (work / "disk-covering-lean.log").read_text(encoding="utf-8", errors="replace")
        overfull = [
            line for line in log.splitlines()
            if line.startswith(("Overfull \\hbox", "Overfull \\vbox"))
        ]
        if overfull:
            raise RuntimeError("LaTeX box overflow detected:\n" + "\n".join(overfull))

        expected_pages = 6 + verified_n
        if not re.search(rf"Output written on disk-covering-lean\.pdf \({expected_pages} pages,", log):
            m = re.search(r"Output written on disk-covering-lean\.pdf \((\d+) pages,", log)
            got = m.group(1) if m else "unknown"
            raise RuntimeError(f"expected {expected_pages} PDF pages (6 front + {verified_n} plates), got {got}")

        shutil.copyfile(work / "disk-covering-lean.pdf", OUTPUT)
        print(f"Wrote {OUTPUT.relative_to(ROOT)} ({expected_pages} pages, {verified_n} verified Lean 4.36 cases)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    try:
        build()
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        parser.exit(1, f"Report build failed: {error}\n")


if __name__ == "__main__":
    main()
