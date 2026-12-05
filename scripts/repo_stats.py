#!/usr/bin/env python3
"""Read-only four-dimensional repository statistics for DiskCovering."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
DC = ROOT / "DiskCovering"
BUILD_LEAN = ROOT / ".lake" / "build" / "lib" / "lean"
CASE_RE = re.compile(r"^N([1-9][0-9]*)$")
DATA_NAME_RE = re.compile(
    r"(?:Data|Table|Rows|Book|Payload|Blob|Chunks|Matrix|Catalog|Inputs|Grid|Cells|Boxes|Windows|Certificates)$"
)
BLOCK_RE = re.compile(r"^(?:Block|Slice|Chunk|Row|Group|Part|Seed|Second|Third|Case|Mount|Batch|Band)\d+[A-Z]?$")
NATIVE_RE = re.compile(r"(?<![\w'.!?])native_decide(?![\w'!?])")
KERNEL_DECIDE_RE = re.compile(r"(?<![\w'.!?])decide\s*\+\s*kernel(?![\w'!?])")
SORRY_RE = re.compile(r"(?<![\w'.!?])(?:sorry|admit)(?![\w'!?])")


def strip_comments(text: str) -> str:
    if "/-" in text:
        out = []
        i = 0
        n = len(text)
        while i < n:
            j = text.find("/-", i)
            if j == -1:
                out.append(text[i:])
                break
            out.append(text[i:j])
            depth = 1
            k = j + 2
            while depth and k < n:
                a = text.find("/-", k)
                b = text.find("-/", k)
                if b == -1:
                    k = n
                    break
                if a != -1 and a < b:
                    depth += 1
                    k = a + 2
                else:
                    depth -= 1
                    k = b + 2
            i = k
        text = "".join(out)
    if "--" not in text:
        return text
    return "\n".join(line.split("--", 1)[0] for line in text.splitlines())


def classify_file(path: Path, text: str, code_lines: list[str], nbytes: int) -> str:
    stem = path.stem
    max_line = max((len(l) for l in code_lines), default=0)
    if max_line >= 5000 or (nbytes >= 200_000 and len(code_lines) < 500):
        return "compact_payload"
    if BLOCK_RE.match(stem):
        return "numbered_block"
    if DATA_NAME_RE.search(stem) and nbytes >= 16_384:
        return "data_table"
    return "proof_logic"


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


def _iter_lean_files():
    top = ROOT / "DiskCovering.lean"
    if top.is_file():
        yield top
    yield from sorted(DC.rglob("*.lean"))


def collect(max_case: int | None = None):
    """Return (groups, roles) matching docs/build_pdf.py and CLI reporting."""
    groups = defaultdict(_empty_group)
    roles = defaultdict(lambda: {"files": 0, "raw_lines": 0, "code_lines": 0, "bytes": 0})

    for path in _iter_lean_files():
        rel_root = path.relative_to(ROOT)
        if path == ROOT / "DiskCovering.lean":
            group = "Top"
        else:
            rel = path.relative_to(DC)
            first = rel.parts[0]
            stem = Path(first).stem
            m = CASE_RE.fullmatch(stem)
            if m:
                n = int(m[1])
                if max_case is not None and n > max_case:
                    continue
                group = f"N{n}"
            elif len(rel.parts) == 1:
                group = "Top"
            else:
                group = "Shared"

        raw = path.read_text(encoding="utf-8", errors="ignore")
        nbytes = path.stat().st_size
        raw_lines = raw.splitlines()
        cleaned = strip_comments(raw)
        code_lines = [l for l in cleaned.splitlines() if l.strip()]
        n_code = len(code_lines)

        role = classify_file(path, cleaned, code_lines, nbytes)
        r = roles[role]
        r["files"] += 1
        r["raw_lines"] += len(raw_lines)
        r["code_lines"] += n_code
        r["bytes"] += nbytes

        nat = len(NATIVE_RE.findall(cleaned))
        kdec = len(KERNEL_DECIDE_RE.findall(cleaned))
        sor = len(SORRY_RE.findall(cleaned))
        has_olean = (BUILD_LEAN / rel_root.with_suffix(".olean")).is_file()

        g = groups[group]
        g["files"] += 1
        g["oleans"] += int(has_olean)
        g["bytes"] += nbytes
        g["raw_lines"] += len(raw_lines)
        g["code_lines"] += n_code
        g["native_decide"] += nat
        g["decide_kernel"] += kdec
        g["sorry_or_admit"] += sor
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

    scope = f"N1–N{args.max_case} + Shared" if args.max_case else "All staged cases + Shared"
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
