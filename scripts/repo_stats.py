#!/usr/bin/env python3
"""Read-only four-dimensional repository statistics for DiskCovering."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re

from check_public_style import _mask_non_trivia_spans, mask_trivia


ROOT = Path(__file__).resolve().parents[1]
DC = ROOT / "DiskCovering"
BUILD_LEAN = ROOT / ".lake" / "build" / "lib" / "lean"
CASE_RE = re.compile(r"^N([1-9][0-9]*)$")
DATA_NAME_RE = re.compile(
    r"(?:Data|Table|Rows|Book|Payload|Blob|Chunks|Matrix|Catalog|Inputs|Grid|Cells|Boxes|Windows|Certificates)$"
)
BLOCK_RE = re.compile(r"^(?:Block|Part|Group|Band|Branch|Shard|Chunk|Slice|Batch|Case|Row|Prefix|Front)\d+$")
NATIVE_RE = re.compile(r"(?<![\w'.!?])native_decide(?![\w'!?])")
KERNEL_DECIDE_RE = re.compile(r"(?<![\w'.!?])decide\s*\+\s*kernel(?![\w'!?])")
SORRY_RE = re.compile(r"(?<![\w'.!?])(?:sorry|admit)(?![\w'!?])")


def classify_file(path: Path, code_lines: list[str], code_bytes: int) -> str:
    stem = path.stem
    max_line = max((len(l) for l in code_lines), default=0)
    if max_line >= 5000 or (code_bytes >= 200_000 and len(code_lines) < 500):
        return "compact_payload"
    if BLOCK_RE.match(stem):
        return "numbered_block"
    if DATA_NAME_RE.search(stem) and code_bytes >= 16_384:
        return "data_table"
    return "proof_logic"


def analyze_file(path: Path, *, check_oleans: bool = False, root: Path = ROOT) -> dict:
    raw = path.read_text(encoding="utf-8", errors="ignore")
    nbytes = path.stat().st_size
    source = mask_trivia(raw, keep_literals=True)
    code_lines = [line.rstrip() for line in source.splitlines() if line.strip()]
    code_bytes = len("\n".join(code_lines).encode("utf-8"))
    tokens = _mask_non_trivia_spans(mask_trivia(raw))
    has_olean = 0
    if check_oleans:
        rel_path = path.relative_to(root)
        build_lean = root / ".lake" / "build" / "lib" / "lean"
        has_olean = int((build_lean / rel_path.with_suffix(".olean")).is_file())
    return {
        "bytes": nbytes,
        "raw_lines": len(raw.splitlines()),
        "code_lines": len(code_lines),
        "code_bytes": code_bytes,
        "role": classify_file(path, code_lines, code_bytes),
        "native_decide": len(NATIVE_RE.findall(tokens)),
        "decide_kernel": len(KERNEL_DECIDE_RE.findall(tokens)),
        "sorry_or_admit": len(SORRY_RE.findall(tokens)),
        "has_olean": has_olean,
    }


def _empty_group() -> dict:
    return {
        "files": 0,
        "oleans": 0,
        "bytes": 0,
        "raw_lines": 0,
        "code_lines": 0,
        "proof_files": 0,
        "proof_bytes": 0,
        "proof_code_lines": 0,
        "data_files": 0,
        "data_bytes": 0,
        "data_code_lines": 0,
        "native_decide": 0,
        "decide_kernel": 0,
        "sorry_or_admit": 0,
    }


def _group_for_path(path: Path, root: Path = ROOT) -> tuple[str, int | None]:
    if path == root / "DiskCovering.lean":
        return "Top", None
    rel = path.relative_to(root / "DiskCovering")
    first = rel.parts[0]
    if first == "Results.lean" and len(rel.parts) == 1:
        return "Top", None
    m = CASE_RE.fullmatch(Path(first).stem)
    if m:
        n = int(m[1])
        return f"N{n}", n
    return "Shared", None


def _iter_lean_files(root: Path = ROOT):
    top = root / "DiskCovering.lean"
    if top.is_file():
        yield top
    dc = root / "DiskCovering"
    if dc.is_dir():
        yield from sorted(dc.rglob("*.lean"))


def shared_module_names(root: Path = ROOT) -> list[str]:
    """Return sorted module names for all Shared modules (Basic + 5 shared layers)."""
    names = []
    for path in _iter_lean_files(root):
        group, _ = _group_for_path(path, root)
        if group == "Shared":
            names.append(".".join(path.relative_to(root).with_suffix("").parts))
    return sorted(names)


def collect(max_case: int | None = None, *, root: Path = ROOT, check_oleans: bool = False):
    """Return (groups, roles) matching docs/build_pdf.py and CLI reporting."""
    groups = defaultdict(_empty_group)
    roles = defaultdict(lambda: {"files": 0, "raw_lines": 0, "code_lines": 0, "bytes": 0})

    for path in _iter_lean_files(root):
        group, n = _group_for_path(path, root)
        if n is not None and max_case is not None and n > max_case:
            continue

        stats = analyze_file(path, check_oleans=check_oleans, root=root)
        role = stats["role"]
        r = roles[role]
        r["files"] += 1

        g = groups[group]
        g["files"] += 1
        g["oleans"] += stats["has_olean"]
        for key in ("bytes", "raw_lines", "code_lines"):
            r[key] += stats[key]
            g[key] += stats[key]
        for key in ("native_decide", "decide_kernel", "sorry_or_admit"):
            g[key] += stats[key]

        nbytes = stats["bytes"]
        n_code = stats["code_lines"]
        if role == "proof_logic":
            g["proof_files"] += 1
            g["proof_bytes"] += nbytes
            g["proof_code_lines"] += n_code
        else:
            g["data_files"] += 1
            g["data_bytes"] += nbytes
            g["data_code_lines"] += n_code

    return groups, roles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-case", type=int, default=None, help="restrict case stats to N <= MAX_CASE")
    parser.add_argument("--json", action="store_true", help="emit JSON output")
    args = parser.parse_args()

    groups, roles = collect(args.max_case)
    proof = roles["proof_logic"]
    data_cats = ("compact_payload", "data_table", "numbered_block")
    payload = {
        k: sum(roles[c][k] for c in data_cats)
        for k in ("files", "raw_lines", "code_lines", "bytes")
    }
    total = {k: proof[k] + payload[k] for k in ("files", "raw_lines", "code_lines", "bytes")}
    trust = {
        k: sum(g[k] for g in groups.values())
        for k in ("native_decide", "decide_kernel", "sorry_or_admit")
    }

    if args.json:
        print(json.dumps({
            "max_case": args.max_case,
            "proof_logic": proof,
            "certificate_payloads": payload,
            "roles": dict(roles),
            "total": total,
            "trust": trust,
            "groups": dict(groups),
        }, indent=2))
        return

    if args.max_case is None:
        scope = "All staged cases + Shared"
    elif args.max_case <= 0:
        scope = "Shared + Top only"
    else:
        scope = f"N1–N{args.max_case} + Shared"
    print(f"=== DiskCovering 4D Repository Statistics ({scope}) ===")
    print(f"1. Proof & Checker Logic : {proof['files']:,} files | {proof['code_lines']:,} code LOC | {proof['bytes']/1e6:.2f} MB")
    print(f"2. Certificates & Blocks : {payload['files']:,} files | {payload['code_lines']:,} code LOC | {payload['bytes']/1e6:.2f} MB ({100*payload['bytes']/max(total['bytes'],1):.1f}% of bytes)")
    for c in data_cats:
        b = roles[c]
        print(f"     - {c:16s}: {b['files']:,} files | {b['code_lines']:,} code LOC | {b['bytes']/1e6:.2f} MB")
    print(f"3. Raw Total             : {total['files']:,} files | {total['raw_lines']:,} raw lines | {total['code_lines']:,} code LOC | {total['bytes']/1e6:.2f} MB")
    print(f"4. Trust Footprint       : native_decide={trust['native_decide']:,} | decide+kernel={trust['decide_kernel']:,} | sorry/admit={trust['sorry_or_admit']}")


if __name__ == "__main__":
    main()
