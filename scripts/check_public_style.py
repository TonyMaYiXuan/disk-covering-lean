#!/usr/bin/env python3
"""Read-only layout, naming, namespace, and pre-flight source checks (zero exemptions).

Soundness authority rests on the Lean 4.36.0 kernel (`lake --wfail build`) and the
environment-level Lean auditor (`scripts/audit_axioms.lean` via `scripts/audit_axioms.py`).
This script enforces repository structure, naming, namespaces, hygiene, and fast pre-flight
screens on `.lean` sources.
"""

import argparse
from collections import Counter, defaultdict, deque
import heapq
import json
import os
from pathlib import Path
import re
import statistics


ROOT = Path(__file__).resolve().parents[1]
CASE = re.compile(r"N([1-9][0-9]*)")
LAYERS = {"Root", "Upper", "Lower"}
TOP_FILES = {"Configuration.lean", "Completion.lean"}
EXEMPT_CASE_EXPORTS = {
    "Configuration.lean",
    "Completion.lean",
    "Root/RadiusBounds.lean",
    "Upper/Cover.lean",
    "Lower/Bound.lean",
}
TOP_REPO_FILES = {Path("DiskCovering.lean"), Path("DiskCovering/Results.lean")}
EXPORTS = {"Configuration", "Root.RadiusBounds", "Upper", "Upper.Bound", "Upper.Cover", "Completion"}
HISTORY = re.compile(
    r"Stage\d+|Legacy|Round\d+|Cloud(?![a-z])|Archive|Handoff|Draft|WIP|Scratch|Stub|Hack|Debug|Tmp|Backup|Bak(?![a-z])|PTAssembly|FinalWire|plugs_into"
)
VERSIONED_BK_STRICT = re.compile(r"^[BK]\d+(?:Actual|Clean|New|V\d+)")
VERSIONED_BK = re.compile(r"^[BK]\d+(?:[A-Z][a-z]+)*(?:Actual|Clean|New|Old|Final|Extra|V\d+)")
BANNED_DECL_NAME = re.compile(
    r"(?i)(?:(?<![a-z0-9])(?:legacy|dummy)(?![a-z0-9])|legacy(?=[A-Z_])|dummy(?=[A-Z_])|PTAssembly|FinalWire|plugs_into)"
)
BARE_CARDINAL_K_DIRS = {
    "Eight", "Nine", "Ten", "Eleven", "Twelve", "Thirteen",
    "Fourteen", "Fifteen", "Sixteen", "Seventeen", "Eighteen", "Nineteen", "Twenty",
}
B_DIR = re.compile(r"^B\d+$")
K_DIR = re.compile(r"^K\d+$")
LOWER_CANONICAL = {
    "Exact", "Geometry", "Energy", "Combinatorics", "Candidate",
    "Classification", "Minimality", "Residual", "Certificates", "Assets",
}
FORBIDDEN_B_SUBDIRS = {"Classification", "Residual", "Lower", "Upper"}
CANONICAL_SHARD_WORDS = (
    "Block", "Part", "Group", "Band", "Branch", "Shard",
    "Chunk", "Slice", "Batch", "Case", "Row", "Prefix", "Front",
)
CANONICAL_SHARD_SET = set(CANONICAL_SHARD_WORDS)
SMASHED_STEM = re.compile(
    rf"_\d+[A-Z]|CheckerCheck|DataData|^(?:{'|'.join(CANONICAL_SHARD_WORDS)})\d+Data$"
)
AD_HOC_STEM = re.compile(r"^(?:.+S\d+|Block\d+[a-z]|Helper\d+|.+Hub)$")
BLOCK_SHARD_STEM = re.compile(r"^Block(\d+)$")
ALPHA_NUM_STEM = re.compile(r"^([A-Za-z]+)(\d+)$")
SHARD_EXACT_STEM = re.compile(
    r"^(Part|Group|Band|Branch|Shard|Chunk|Slice|Batch|Case|Row|Prefix|Front)(\d+)$"
)
SHARD_PREFIXED_STEM = re.compile(
    r"^(.+?)(Part|Group|Band|Branch|Shard|Chunk|Slice|Batch|Block)(\d+)$"
)
BROAD_PARENT_DIRS = {
    "Root", "Upper", "Lower", "Exact", "Geometry", "Energy",
    "Combinatorics", "Candidate", "Classification", "Minimality", "Residual",
}
SHARED_LAYER_ALLOWED_DEPS = {
    "Basic": set(),
    "Combinatorics": {"Basic"},
    "Exact": {"Basic"},
    "Geometry": {"Basic", "Combinatorics", "Exact"},
    "Energy": {"Basic", "Combinatorics", "Exact", "Geometry"},
    "Proof": {"Basic", "Combinatorics", "Exact", "Geometry"},
}
BK_STEM = re.compile(r"^[BK]\d+$")
DECIDE_WORD = re.compile(r"(?<![\w'.!?])(?:native_decide|decide)(?![\w'!?])")
TRIVIA = re.compile(r'/\-|--|«[^»]*»|r(?<![\w\']r)(?P<hashes>\#*)"|"')
BLOCK = re.compile(r'/\-|-\/')
STRING_END = re.compile(r'\\[\s\S]|"')
IDENT = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)"
MODULE = rf"{IDENT}(?:\.{IDENT})*"
IMPORT = re.compile(rf"\s*((?:(?:public|meta|private)\s+)*)import\s+(?:(all)\s+)?({MODULE})")
FORBIDDEN = re.compile(r"(?<![\w'.!?])(?:sorry|admit|axiom|Float)(?![\w'!?])|#print\s+axioms\b")
UNSAFE_DECL = re.compile(
    r"(?:^|;[ \t]*)(?:@\[[^\]]*\][ \t]*)*(?:(?:public|private|protected|meta|noncomputable|partial|scoped|local)[ \t]+)*unsafe(?![\w'!?])",
    re.MULTILINE,
)
EXTERN_ATTR = re.compile(r"@\[[^\]]*(?<![\w'.!?])(?:extern|implemented_by)(?![\w'!?])[^\]]*\]")
AXIOM_PRINT = re.compile(r"#print\s+axioms\b")
BARE_OPEN_CLASSICAL = re.compile(
    r"(?<![\w'.!?])open\b(?!\s+scoped\b)(?:[^\S\n]+|\n[ \t]+)"
    rf"(?:{MODULE}(?:[^\S\n]+|\n[ \t]+))*"
    r"(?:_root_\.)?Classical(?![\w'.!?])"
)
NATIVE = re.compile(r"(?<![\w'.!?])native_decide(?![\w'!?])")
FIN_CASES_FANOUT = re.compile(
    r"(?<![\w'.!?])fin_cases\b[^;\n]*<\s*;\s*>[^\n]{0,200}?(?:native_decide|decide\s*\+\s*native)(?![\w'!?])"
)
AUTO_IMPLICIT_REDUNDANT = re.compile(r"^[ \t]*set_option\s+autoImplicit\s+false[ \t]*$", re.MULTILINE)
LINTER_FALSE = re.compile(r"(?<![\w'.!?])set_option\s+(linter\.[A-Za-z0-9_.]+)\s+false(?![\w'!?])")
MAX_HEARTBEATS_ZERO = re.compile(r"(?<![\w'.!?])set_option\s+maxHeartbeats\s+0+(?![\w'!?])")
BARE_NS_CANDIDATE = re.compile(
    r"(?:^|-/)[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:public|private|protected)[ \t]+)*"
    r"namespace[ \t]+(?!DiskCovering(?:\.|[ \t\r\n]|$))",
    re.MULTILINE,
)
SCOPE_CMD = re.compile(
    rf"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:public|private|protected|noncomputable|meta)[ \t]+)*"
    rf"(?:(namespace)[ \t]+({MODULE})|(section)(?:[ \t]+({IDENT}))?|(mutual)\b|(end)(?:[ \t]+({MODULE}))?)"
    r"(?=[ \t]*(?:--|$|/-|\r?\n|\Z))",
    re.MULTILINE,
)
DUP_RADIUS_BOUNDS = re.compile(r"^[ \t]*(?:(?:public|private|protected)\s+)*(?:theorem|lemma)\s+radius_bounds\b", re.MULTILINE)
_LEAK_SUBSTRS = (
    "cases/", "theory/", "Lean4/", ".py",
    "/Volumes/", "/Users/", "/content/", "/tmp/", "/home/", "W/DiskCovering/",
    ".olean", 'declarations ["', "Paste inside", "Type Mismatch #", "BUG-FIXED",
    "GAP #", "zero edits", "Folded from", ".md", ".json.gz", "``",
)
_LEAK_CI_SUBSTRS = (
    "not compiled", "uncompiled", "not been compiled", "without running lean",
    "without running `lake", "authored without", "no lean process", "no lean execution",
    "authoring session", "authoring environment", "source proposal", "proposal bundle",
    "not editable here", "wiring remains open", "unfinished certificate layer",
    "still needs measurement",
)
LEAK_RE = re.compile(
    r"(?:cases/\d+/|theory/|Lean4/|\b[a-zA-Z0-9_]+\.py\b|"
    r"/Volumes/|/Users/|/content/|/tmp/|/home/|W/DiskCovering/|"
    r"\.olean\b|declarations\s+\[\"|Paste inside|Type Mismatch #|BUG-FIXED|GAP #|zero edits|Folded from|"
    r"\b[a-zA-Z0-9_/-]+\.md\b|\.json\.gz\b|(?<!`)``(?!`))"
)
LEAK_CI_RE = re.compile(
    r"\b(?:not compiled|uncompiled|not been compiled|without running lean|"
    r"without running `lake|authored without|no lean process|no lean execution|"
    r"authoring session|authoring environment|source proposal|proposal bundle|"
    r"not editable here|wiring remains open|unfinished certificate layer|"
    r"still needs measurement)\b",
    re.IGNORECASE,
)
DC_COMMENT_REF = re.compile(r"(?<![\w.])(DiskCovering(?:\.[A-Z][A-Za-z0-9_]*)+)(?![\w])")
COMMENT_TOK = re.compile(r'/\-|--|r\#*"|"|«')
CHAR_LIT = re.compile(r"(?<![\w'])\'(?:[^\'\\\n]|\\.)\'")


def discover_public_scripts(root):
    """Discover legitimate public Python scripts in `scripts/` and `docs/` dynamically."""
    names = set()
    for subdir in ("scripts", "docs"):
        d = root / subdir
        if d.is_dir():
            names.update(p.name for p in d.glob("*.py"))
    return names


def _mask_non_trivia_spans(code):
    """Mask guillemets and char literals while preserving offsets and newlines."""
    if "«" in code:
        code = re.sub(r"«[^»]*»", lambda m: "@" + re.sub(r"[^\n]", " ", m[0][1:]), code)
    if "'" in code:
        code = CHAR_LIT.sub(lambda m: "@" + " " * (len(m[0]) - 1), code)
    return code


def mask_trivia(source, *, partial=False, keep_literals=False):
    """Mask comments and, by default, literals while preserving source offsets."""
    if all(marker not in source for marker in ('/-', '--', '"', '«')):
        return source
    pieces = []
    end = 0
    for match in iter(lambda: TRIVIA.search(source, end), None):
        start = match.start()
        pieces.append(source[end:start])
        token = match[0]
        end = match.end()
        if token == "/-":
            depth = 1
            while depth and (marker := BLOCK.search(source, end)):
                depth += 1 if marker[0] == "/-" else -1
                end = marker.end()
            if depth:
                if not partial:
                    raise ValueError("unclosed block comment")
                end = len(source)
        elif token == "--":
            newline = source.find("\n", end)
            end = len(source) if newline == -1 else newline
        elif token == '"':
            k = end
            while True:
                q = source.find('"', k)
                if q == -1:
                    if not partial:
                        raise ValueError("unclosed string")
                    end = len(source)
                    break
                bs = 0
                p2 = q - 1
                while p2 >= end and source[p2] == '\\':
                    bs += 1
                    p2 -= 1
                if bs % 2 == 0:
                    end = q + 1
                    break
                k = q + 1
        elif token.startswith("r"):
            delimiter = '"' + match["hashes"]
            close = source.find(delimiter, end)
            if close == -1:
                if not partial:
                    raise ValueError("unclosed raw string")
                end = len(source)
            else:
                end = close + len(delimiter)
        else:
            pieces.append(token)
            continue
        seg = source[start:end]
        is_comment = token in {"/-", "--"}
        if keep_literals and not is_comment:
            pieces.append(seg)
            continue
        hidden = " " * len(seg) if "\n" not in seg else "\n".join(" " * len(line) for line in seg.split("\n"))
        pieces.append(hidden if is_comment else "@" + hidden[1:])
    pieces.append(source[end:])
    return "".join(pieces)


CASE_SPECIFIC_NAME = re.compile(r"(?<![\w'])(?:N[1-9][0-9]*|B[0-9]+)(?![\w'!?])")


def iter_comments(source):
    """Yield comment offsets and text, skipping strings and quoted identifiers."""
    n = len(source)
    pos = 0
    while True:
        m = COMMENT_TOK.search(source, pos)
        if not m:
            break
        tok = m.group(0)
        start, end = m.start(), m.end()
        if tok == '--':
            nl = source.find('\n', end)
            c_end = n if nl == -1 else nl
            yield start, source[start:c_end]
            pos = c_end
        elif tok == '/-':
            depth = 1
            k = end
            while depth and k < n:
                a = source.find('/-', k)
                b = source.find('-/', k)
                if b == -1:
                    k = n
                    break
                if a != -1 and a < b:
                    depth += 1
                    k = a + 2
                else:
                    depth -= 1
                    k = b + 2
            yield start, source[start:k]
            pos = k
        elif tok == '«':
            e = source.find('»', end)
            pos = n if e == -1 else e + 1
        elif tok == '"':
            k = end
            while True:
                q = source.find('"', k)
                if q == -1:
                    pos = n
                    break
                bs = 0
                p2 = q - 1
                while p2 >= end and source[p2] == '\\':
                    bs += 1
                    p2 -= 1
                if bs % 2 == 0:
                    pos = q + 1
                    break
                k = q + 1
        else:
            if start > 0 and (source[start - 1].isalnum() or source[start - 1] in "_'"):
                pos = start + 1
            else:
                delim = '"' + '#' * (len(tok) - 2)
                e = source.find(delim, end)
                pos = n if e == -1 else e + len(delim)


def iter_comment_leaks(source, public_scripts=()):
    """Yield (offset, snippet) for internal research-repo paths or leaked notes in comments."""
    has_cs = any(tok in source for tok in _LEAK_SUBSTRS) and bool(LEAK_RE.search(source))
    low = source.lower()
    has_ci = any(tok in low for tok in _LEAK_CI_SUBSTRS) and bool(LEAK_CI_RE.search(source))
    if not has_cs and not has_ci:
        return
    for start, chunk in iter_comments(source):
        cs_hit = has_cs and bool(LEAK_RE.search(chunk)) and not any(pub in chunk for pub in public_scripts)
        ci_hit = has_ci and bool(LEAK_CI_RE.search(chunk))
        if cs_hit or ci_hit:
            yield start, chunk.strip().splitlines()[0][:80]


def _dc_ref_exists(ref, chunk, end_pos, all_modules, all_dirs, root, ns_cache):
    parts = ref.split(".")
    if len(parts) < 2 or parts[0] != "DiskCovering":
        return True
    if parts[1] in ("Results", "Basic"):
        return True
    if chunk[end_pos : end_pos + 2] == ".*" and ref in all_dirs:
        return True
    m_case = CASE.fullmatch(parts[1])
    if m_case:
        n = int(m_case[1])
        if len(parts) == 2:
            return f"DiskCovering.N{n}" in all_modules
        if any(".".join(parts[:k]) in all_modules for k in range(3, len(parts) + 1)):
            return True
        if len(parts) == 3 and (
            parts[2] in ("Lower", "Root", "Upper", f"optimalRadius_{n}") or parts[2][:1].islower()
        ):
            return True
        if len(parts) == 4 and parts[2] in ("Root", "Lower", "Upper") and parts[3][:1].islower():
            return True
    elif any(".".join(parts[:k]) in all_modules for k in range(2, len(parts) + 1)):
        return True
    # Fallback for real namespaces / declarations whose parent directory exists (e.g.
    # `DiskCovering.Energy.Schur.Exact.HermitianSchur` in `HermitianSchur.lean`, or
    # `DiskCovering.Proof.NoStrictCover` in `StrictCompetitor.lean`).
    if root is not None:
        search_dir = None
        for k in range(len(parts) - 1, 1, -1):
            pfx = ".".join(parts[:k])
            if pfx in all_dirs:
                search_dir = root.joinpath(*parts[:k])
                break
        if search_dir is not None:
            if search_dir not in ns_cache:
                decls = set()
                # Search only inside this directory (excluding sub-dirs that belong to separate deeper cases).
                for p in search_dir.glob("*.lean"):
                    txt = p.read_text(encoding="utf-8", errors="ignore")
                    if ref.split(".")[0] == "DiskCovering":
                        if "namespace" in txt:
                            for m_ns in re.finditer(r"(?m)^\s*namespace\s+(DiskCovering(?:\.[A-Za-z0-9_]+)+)", txt):
                                decls.add(m_ns.group(1))
                        if len(parts) >= 3:
                            for m_d in re.finditer(
                                r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|meta)\s+)*"
                                r"(?:def|theorem|lemma|abbrev|structure|class|inductive)\s+([A-Za-z0-9_']+)",
                                txt,
                            ):
                                decls.add(m_d.group(1))
                ns_cache[search_dir] = decls
            decls = ns_cache[search_dir]
            # Check exact namespace prefix OR declaration name directly under the directory's namespace.
            if any(".".join(parts[:k]) in decls for k in range(2, len(parts) + 1)):
                return True
            parent_ns = ".".join(search_dir.relative_to(root).parts)
            if len(parts) >= 2 and ".".join(parts[:-1]) == parent_ns and parts[-1] in decls:
                return True
    return False


def iter_broken_dc_comment_refs(source, all_modules, all_dirs=(), root=None, ns_cache=None):
    """Yield (offset, ref) for non-existent `DiskCovering.*` module paths cited in comments."""
    if not all_modules or "DiskCovering." not in source:
        return
    if ns_cache is None:
        ns_cache = {}
    for start, chunk in iter_comments(source):
        for m in DC_COMMENT_REF.finditer(chunk):
            ref = m.group(1)
            if not _dc_ref_exists(ref, chunk, m.end(), all_modules, all_dirs, root, ns_cache):
                yield start + m.start(), ref


def check_whitespace_hygiene(path, raw_source, issue):
    """Report trailing whitespace, 4+ consecutive blank lines, and trailing EOF blank lines."""
    lines = raw_source.split("\n")
    trailing_lines = [i for i, line in enumerate(lines, 1) if line.endswith((" ", "\t"))]
    if trailing_lines:
        first_line = trailing_lines[0]
        off = sum(len(l) + 1 for l in lines[:first_line - 1])
        issue(
            path,
            f"trailing whitespace ({len(trailing_lines)} line(s), first on line {first_line})",
            raw_source,
            off,
        )
    blank_run = re.search(r"\n(?:[ \t]*\n){4,}", raw_source)
    if blank_run:
        issue(path, "4 or more consecutive blank lines", raw_source, blank_run.start() + 1)
    if raw_source.endswith("\n\n"):
        issue(path, "trailing blank line(s) at EOF", raw_source, len(raw_source) - 1)


def check_banned_decl_names(path, code, issue):
    """Flag banned process/placeholder tokens in declaration names."""
    if not any(tok in code.lower() for tok in ("legacy", "dummy", "ptassembly", "finalwire", "plugs_into")):
        return
    for match in DECL_NAME.finditer(code):
        if BANNED_DECL_NAME.search(match[1]):
            issue(path, f"banned process/placeholder token in declaration name `{match[1]}`", code, match.start(1))


def iter_long_vec_lits(code, threshold=16):
    """Yield (offset, elem_count) for `![...]` literals with >= `threshold` elements in masked `code`."""
    if "![" not in code:
        return
    cleaned = _mask_non_trivia_spans(code)
    n = len(cleaned)
    pos = 0
    while True:
        idx = cleaned.find("![", pos)
        if idx == -1:
            break
        pos = idx + 2
        if idx > 0 and (cleaned[idx - 1].isalnum() or cleaned[idx - 1] in "_'!?»"):
            continue
        depth_sq = 0
        depth_par = 0
        depth_cur = 0
        depth_chev = 0
        j = idx + 1
        count = 0
        saw_elem = False
        closed = False
        while j < n:
            ch = cleaned[j]
            if ch == "[":
                depth_sq += 1
                if depth_sq > 1:
                    saw_elem = True
            elif ch == "]":
                depth_sq -= 1
                if depth_sq == 0:
                    if saw_elem:
                        count += 1
                    closed = True
                    break
            elif ch == "(":
                depth_par += 1
                saw_elem = True
            elif ch == ")":
                if depth_par > 0:
                    depth_par -= 1
            elif ch == "{":
                depth_cur += 1
                saw_elem = True
            elif ch == "}":
                if depth_cur > 0:
                    depth_cur -= 1
            elif ch == "⟨":
                depth_chev += 1
                saw_elem = True
            elif ch == "⟩":
                if depth_chev > 0:
                    depth_chev -= 1
            elif ch == "," and depth_sq == 1 and depth_par == 0 and depth_cur == 0 and depth_chev == 0:
                if saw_elem:
                    count += 1
                saw_elem = False
            elif not ch.isspace() and depth_sq == 1:
                saw_elem = True
            j += 1
        if closed and count >= threshold:
            yield idx, count


def imports(code):
    module = re.match(r"\s*module\b", code)
    end = module.end() if module else 0
    header = []
    while match := IMPORT.match(code, end):
        modifiers, all_import, name = match.groups()
        header.append((match.start(3), modifiers.split(), all_import, name.replace("«", "").replace("»", "")))
        end = match.end()
    return header, end


def inspect_full(path, check_body, facade, *, need_namespaces=False):
    raw_bytes = path.read_bytes()
    has_crlf = b"\r\n" in raw_bytes
    source = raw_bytes.decode("utf-8")
    if check_body:
        has_placeholder = any(word in source for word in ("sorry", "admit", "axiom", "Float", "#print", "unsafe", "extern", "implemented_by"))
        has_native_pair = "native_decide" in source and ("Classical" in source or "fin_cases" in source)
        has_dup_rb = "radius_bounds" in source and path.name != "RadiusBounds.lean"
        has_auto_imp = "autoImplicit" in source
        has_linter_false = "linter." in source and "false" in source
        has_bare_ns = "namespace" in source and bool(BARE_NS_CANDIDATE.search(source))
        has_max_hb0 = "maxHeartbeats" in source and bool(MAX_HEARTBEATS_ZERO.search(source))
        has_vec_lit = "![" in source
        has_decl_tok = any(tok in source.lower() for tok in ("legacy", "dummy", "ptassembly", "finalwire", "plugs_into"))
        has_ns_check = need_namespaces and "namespace" in source
        if (
            facade or has_placeholder or has_native_pair or has_dup_rb
            or has_auto_imp or has_linter_false or has_bare_ns or has_max_hb0
            or has_vec_lit or has_decl_tok or has_ns_check
        ):
            code = mask_trivia(source)
            return (code, *imports(code), source, has_crlf)
    # Fast header-only parse when body has none of the code triggers
    prefix = source[:8192]
    if len(source) > 8192:
        nl = source.find("\n", 8192)
        prefix = source[:nl + 1] if nl != -1 else source
    code = mask_trivia(prefix, partial=len(prefix) < len(source))
    header, end = imports(code)
    if len(prefix) < len(source) and not code[end:].strip():
        code = mask_trivia(source)
        header, end = imports(code)
    return code, header, end, source, has_crlf


def inspect(path, check_body, facade):
    """Backward-compatible 3-tuple (code, header, header_end) for external scripts."""
    code, header, end, _, _ = inspect_full(path, check_body, facade)
    return code, header, end


def scoped_commands(code, declarations=()):
    """Visit namespace commands and selected declarations with their enclosing scopes."""
    scopes = []
    for match in heapq.merge(SCOPE_CMD.finditer(code), declarations, key=lambda m: m.start()):
        if match.re is DECL_NAME:
            yield match, tuple(part for kind, part in scopes if kind == "ns")
            continue
        ns_kw, ns_arg, sec_kw, sec_arg, mut_kw, end_kw, end_arg = match.groups()
        if ns_kw:
            parts = ns_arg.replace("«", "").replace("»", "").split(".")
            yield match, tuple(part for kind, part in scopes if kind == "ns")
            for part in parts:
                scopes.append(("ns", part))
        elif sec_kw:
            scopes.append(("sec", sec_arg))
        elif mut_kw:
            scopes.append(("mut", None))
        elif end_kw:
            if not scopes:
                continue
            if not end_arg:
                scopes.pop()
            else:
                parts = end_arg.replace("«", "").replace("»", "").split(".")
                if len(parts) == 1 and scopes[-1] == ("sec", parts[0]):
                    scopes.pop()
                else:
                    for part in reversed(parts):
                        if scopes and scopes[-1] == ("ns", part):
                            scopes.pop()
                        else:
                            break


def iter_namespaces(code):
    for match, scope in scoped_commands(code):
        name = match[2]
        yield match.start(), bool(scope), name, name.replace("«", "").replace("»", "").split(".")


def check_top_level_namespaces(path, code, issue):
    """Ensure no file opens a truly top-level bare namespace outside DiskCovering.*."""
    if "namespace" not in code:
        return
    for offset, active_ns, ns_arg, parts in iter_namespaces(code):
        if (not active_ns and parts[0] != "DiskCovering") or (
            parts[0] == "_root_" and (len(parts) < 2 or parts[1] != "DiskCovering")
        ):
            issue(path, f"top-level bare `namespace {ns_arg}` outside `DiskCovering.*`", code, offset)


CASE_TAG = re.compile(r"N([1-9][0-9]*)(?:[A-Z][A-Za-z0-9_]*)?")
DECL_NAME = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:private|protected|public|noncomputable|partial|unsafe|meta)[ \t]+)*"
    r"(?:def|theorem|lemma|abbrev|instance|structure|class|inductive|opaque|axiom)[ \t]+([^\s:({\[]+)",
    re.M,
)


def check_shared_names(path, source, code, issue):
    """Check case and branch tags in shared names and comments, allowing local variables."""
    if not CASE_SPECIFIC_NAME.search(source):
        return

    def check(text, offset):
        for tag in CASE_SPECIFIC_NAME.finditer(text):
            issue(path, f"case-specific name `{tag[0]}` in shared module", source, offset + tag.start())

    for start, chunk in iter_comments(source):
        check(chunk, start)
    for match in SCOPE_CMD.finditer(code):
        if match[1]:
            check(match[2], match.start(2))
    for match in DECL_NAME.finditer(code):
        check(match[1], match.start(1))
    for offset, _, _, name in imports(code)[0]:
        check(name, offset)


def tagged_declarations(code):
    decls = [m for m in DECL_NAME.finditer(code) if re.search(r"\bN[1-9]", m[1])]
    if not decls:
        return
    for match, scope in scoped_commands(code, decls):
        if match.re is DECL_NAME:
            parts = match[1].replace("«", "").replace("»", "").split(".")
            name = tuple(parts[1:]) if parts[0] == "_root_" else scope + tuple(parts)
            yield match, name


def imported_tagged_names(root, code, number):
    """Resolve ambiguous dotted prefixes only in the case's own import closure."""
    seen = set()
    pending = [code]
    while pending:
        for _, _, _, module in imports(pending.pop())[0]:
            if module in seen or not module.startswith(f"DiskCovering.N{number}."):
                continue
            seen.add(module)
            path = root.joinpath(*module.split(".")).with_suffix(".lean")
            if path.is_file():
                source = mask_trivia(path.read_text(encoding="utf-8"))
                yield from (name for _, name in tagged_declarations(source))
                pending.append(source)


def check_case_namespace(path, code, number, issue, root=ROOT):
    """Screen explicit namespaces and dotted names. Lean checks the compiled declarations."""
    if path.name == "NativeKernel.lean":
        required = f"DiskCovering.N{number}.Lower.NativeKernel"
        if top_level_namespaces(code) != [required]:
            issue(path, f"native kernel must open exactly `namespace {required}`")
    for offset, _, raw, parts in iter_namespaces(code):
        for part in parts:
            match = CASE_TAG.fullmatch(part)
            if match and int(match[1]) != number:
                issue(path, f"cross-case namespace `{raw}` in N{number}", code, offset)
                break
    decls = list(tagged_declarations(code))
    declared = {name for _, name in decls}
    loaded = False
    for decl, name in decls:
        for i, part in enumerate(name[:-1]):
            match = CASE_TAG.fullmatch(part)
            if not match or int(match[1]) == number:
                continue
            if not loaded and name[:i + 1] not in declared:
                declared.update(imported_tagged_names(root, code, number))
                loaded = True
            if name[:i + 1] not in declared:
                issue(path, f"cross-case namespace in declaration `{decl[1]}` in N{number}", code, decl.start())
            break


def isolated_root_cases(root):
    """Cases whose radius has no closed form (`analytic_expression` is null) in data/radii.json."""
    path = root / "data" / "radii.json"
    if not path.is_file():
        return frozenset()
    cases = json.loads(path.read_text(encoding="utf-8")).get("cases", [])
    return frozenset(c["n"] for c in cases if c.get("analytic_expression") is None)


def check_case_contract(path, code, number, issue, isolated=frozenset()):
    relative = "/".join(path.parts[2:])
    contracts = {
        "Upper/Cover.lean": ("", ("covers_optimal",)),
        "Lower/Bound.lean": (".Lower", ("no_strict_cover",)),
        "Completion.lean": ("", (f"optimalRadius_{number}",)),
        "Root/RadiusBounds.lean": ("", ("radius_pos", "radius_bounds")),
    }
    if relative == "Configuration.lean":
        # `radius` and `centers` are declared once per case, in Configuration.lean.
        if not re.search(
            r"(?m)^\s*(?:@\[expose\][ \t]+)?(?:public[ \t]+)?(?:noncomputable[ \t]+)?(?:abbrev|def)[ \t]+radius\b", code
        ):
            issue(path, "Configuration.lean must declare `radius`")
        if not re.search(
            r"(?m)^\s*(?:@\[expose\][ \t]+)?(?:public[ \t]+)?(?:noncomputable[ \t]+)?(?:abbrev|def)[ \t]+centers\b", code
        ):
            issue(path, "Configuration.lean must declare `centers`")
    if relative == "Root/Isolation.lean" and number in isolated:
        # Isolated-root cases export the uniqueness of the root here.
        if not re.search(r"(?m)^\s*(?:public[ \t]+)?theorem[ \t]+root_exists_unique\b", code):
            issue(path, "isolated-root case must export `theorem root_exists_unique` here")
    if relative not in contracts:
        return
    suffix, theorems = contracts[relative]
    required = f"DiskCovering.N{number}{suffix}"
    if top_level_namespaces(code) != [required]:
        issue(path, f"contract must open exactly `namespace {required}`")
    for name in theorems:
        if not re.search(rf"(?m)^\s*(?:public[ \t]+)?theorem[ \t]+{name}\b", code):
            issue(path, f"missing public contract theorem `{name}`")
    if relative == "Completion.lean" and re.search(r"\btheorem[ \t]+covers_optimal\b", code):
        issue(path, "`covers_optimal` belongs in Upper/Cover.lean")


def top_level_namespaces(code):
    """Return top-level namespace strings declared in masked source `code`."""
    if "namespace" not in code:
        return []
    return [
        ".".join(parts[1:] if parts[0] == "_root_" else parts)
        for _, active_ns, _, parts in iter_namespaces(code)
        if not active_ns
    ]


def top_level_namespace_entries(code):
    """Return (offset, normalized_name) for top-level namespace commands in masked `code`."""
    if "namespace" not in code:
        return []
    return [
        (offset, ".".join(parts[1:] if parts[0] == "_root_" else parts))
        for offset, active_ns, _, parts in iter_namespaces(code)
        if not active_ns
    ]


def _ns_matches(ns, expected_prefix):
    return ns == expected_prefix or ns.startswith(expected_prefix + ".")


def check_strict_namespace(path, code, header_end, number, is_shared, is_top_repo, issue, *, enforce=True):
    """Evaluate strict namespace-vs-path rule.

    Returns (counted_in_case_stats, is_mismatch, is_unnamespaced, is_import_only_internal).
    """
    has_body = bool(code[header_end:].strip())
    entries = top_level_namespace_entries(code)
    if is_top_repo:
        if path == Path("DiskCovering.lean"):
            return False, False, False, False
        if enforce and has_body:
            if not entries:
                issue(path, "top repo module with declarations must open `namespace DiskCovering`", code, header_end)
            else:
                for off, ns in entries:
                    if not _ns_matches(ns, "DiskCovering"):
                        issue(path, f"namespace `{ns}` outside `DiskCovering`", code, off)
        return False, False, False, False

    if is_shared:
        if len(path.parts) == 2:
            expected = "DiskCovering"
        else:
            expected = f"DiskCovering.{path.parts[1]}"
        dir_expected = ".".join(path.parent.parts)
        if not entries:
            if enforce:
                issue(path, f"un-namespaced shared module (expected prefix `{dir_expected}`)", code, header_end)
            return True, False, True, not has_body
        mism_top = [(off, ns) for off, ns in entries if not _ns_matches(ns, expected)]
        mism_dir = [(off, ns) for off, ns in entries if not _ns_matches(ns, dir_expected)]
        if enforce:
            for off, ns in mism_dir:
                issue(path, f"shared namespace `{ns}` does not match directory prefix `{dir_expected}`", code, off)
        return True, bool(mism_top), bool(mism_dir), not has_body

    # Case module
    if path == Path("DiskCovering") / f"N{number}.lean":
        return False, False, False, False
    in_case_rel = "/".join(path.parts[2:])
    contract_prefix = f"DiskCovering.N{number}"
    if in_case_rel in EXEMPT_CASE_EXPORTS:
        if not has_body and not entries:
            return False, False, False, False
        if enforce:
            if not entries:
                issue(path, f"public contract module must open `namespace {contract_prefix}`", code, header_end)
            else:
                for off, ns in entries:
                    if not _ns_matches(ns, contract_prefix):
                        issue(path, f"public export namespace `{ns}` outside `{contract_prefix}`", code, off)
        return False, False, False, False

    expected = ".".join(path.parent.parts)
    if not entries:
        if enforce:
            issue(path, f"un-namespaced internal module (expected prefix `{expected}`)", code, header_end)
        return True, False, True, not has_body
    mism = [(off, ns) for off, ns in entries if not _ns_matches(ns, expected)]
    if enforce:
        for off, ns in mism:
            issue(path, f"namespace `{ns}` does not match directory prefix `{expected}`", code, off)
    return True, bool(mism), False, not has_body


def has_stale_case_suffix(path, number, sibling_stems):
    """Return True if a non-series filename carries a stale trailing case number."""
    stem = path.stem
    suffix = str(number)
    if not stem.endswith(suffix) or len(stem) <= len(suffix):
        return False
    prefix = stem[:-len(suffix)]
    if prefix[-1].isdigit():
        return False
    if BK_STEM.fullmatch(stem) or prefix in CANONICAL_SHARD_SET:
        return False
    numbered_siblings = [
        sib[len(prefix):]
        for sib in sibling_stems
        if sib.startswith(prefix) and sib[len(prefix):].isdigit()
    ]
    if len(numbered_siblings) >= 3 or any(d.startswith("0") for d in numbered_siblings):
        return False
    return True


def check_redundant_prefix(pdir, issue, root=ROOT):
    """Forbid direct children of `pdir` starting with `pdir.name` followed by uppercase or digit."""
    pname = pdir.name
    plen = len(pname)
    for entry in sorted(pdir.iterdir()):
        if entry.name == ".DS_Store":
            continue
        cname = entry.stem if entry.is_file() else entry.name
        if cname.startswith(pname) and len(cname) > plen and (cname[plen].isupper() or cname[plen].isdigit()):
            issue(entry.relative_to(root), f"redundant `{pname}` prefix on direct child of `{pname}/`")


def check_shard_dir(dp, lean_files, issue, root, min_files, max_median_bytes):
    """Warn if a pure-data directory has excessive micro-shard fragmentation.

    Parallel verification shard directories (`native_decide` / `decide`) are naturally small
    and are never penalized by byte size.
    """
    if len(lean_files) < min_files:
        return None
    sizes = [(dp / f).stat().st_size for f in lean_files]
    med = statistics.median(sizes)
    if med >= max_median_bytes:
        return None
    for f in lean_files:
        raw = (dp / f).read_text(encoding="utf-8", errors="ignore")
        if "decide" in raw:
            code = mask_trivia(raw, partial=True)
            if DECIDE_WORD.search(code):
                return None
    rel = dp.relative_to(root)
    issue(
        rel,
        f"pure-data micro-shard fragmentation: {len(sizes)} .lean data files with median size {med:,.0f} B (< {max_median_bytes:,} B)",
        warning=True,
    )
    return (str(rel), len(sizes), med)


def precompiled_native_modules(root):
    """Return module names marked `precompileModules = true` in lakefile.toml."""
    lf = root / "lakefile.toml"
    if not lf.is_file():
        return set()
    txt = lf.read_text(encoding="utf-8")
    out = set()
    for blk in re.split(r"(?=\[\[lean_lib\]\])", txt):
        if "precompileModules = true" not in blk:
            continue
        m = re.search(r"roots\s*=\s*\[([^\]]*)\]", blk, re.S)
        if m:
            for item in re.findall(r'"([^"]+)"', m.group(1)):
                out.add(item)
    return out


def check_case_structure(case, number, files, issue, root=ROOT, *, min_shard_files=50, max_shard_median=5000):
    """Enforce directory-tree, asset-layout, and filename invariants inside DiskCovering/N<n>/."""
    case_dir = root / case
    micro_dirs = []
    if case_dir.is_dir():
        for entry in sorted(case_dir.iterdir()):
            if entry.name == ".DS_Store" and entry.is_file():
                continue
            if not (entry.name in LAYERS and entry.is_dir() or entry.name in TOP_FILES and entry.is_file()):
                issue(entry.relative_to(root), "unexpected case top-level entry")

        lower_dir = case_dir / "Lower"
        lower_buckets = set()
        if lower_dir.is_dir():
            for entry in sorted(lower_dir.iterdir()):
                if entry.is_dir():
                    if entry.name not in LOWER_CANONICAL and not B_DIR.fullmatch(entry.name):
                        issue(
                            entry.relative_to(root),
                            f"non-canonical Lower/ level-1 directory `{entry.name}` (use canonical layer or B<b>/)",
                        )
                    if not B_DIR.fullmatch(entry.name):
                        lower_buckets.add(entry.name)

        for dirpath, dirnames, filenames in os.walk(case_dir):
            dirnames.sort()
            filenames.sort()
            dp = Path(dirpath)
            rel_dir = dp.relative_to(case_dir)
            parts = rel_dir.parts
            rel_path = dp.relative_to(root)
            real_files = [f for f in filenames if f != ".DS_Store"]
            lean_files = [f for f in real_files if f.endswith(".lean")]
            data_files = [f for f in real_files if not f.endswith(".lean")]

            if (
                len(parts) == 1
                or (len(parts) == 2 and parts[0] == "Lower" and B_DIR.fullmatch(parts[1]))
                or (len(parts) >= 3 and parts[0] == "Lower" and B_DIR.fullmatch(parts[1]) and K_DIR.fullmatch(dp.name))
            ):
                check_redundant_prefix(dp, issue, root=root)

            if parts:
                if parts[-1] in (f"N{number}", *parts[:-1]):
                    issue(rel_path, f"duplicate directory segment `{parts[-1]}` in path")
                if not real_files and len(dirnames) == 1:
                    issue(rel_path, f"0-file pass-through directory wrapping `{dirnames[0]}/`")
                elif not real_files and not dirnames:
                    issue(rel_path, "empty directory inside case")

            if len(parts) >= 2 and parts[0] == "Lower" and parts[1] == "Assets":
                for name in lean_files:
                    issue(rel_path / name, "`.lean` modules are forbidden inside `Lower/Assets/`")

            if len(parts) >= 3 and parts[0] == "Lower" and B_DIR.fullmatch(parts[1]):
                if parts[-1] in FORBIDDEN_B_SUBDIRS:
                    issue(rel_path, f"forbidden cross-cut subdirectory `{parts[-1]}` inside `Lower/{parts[1]}/`")
                if parts[-1] in lower_buckets:
                    issue(
                        rel_path,
                        f"parallel bucket `{parts[-1]}` inside `Lower/{parts[1]}/` duplicates `Lower/{parts[-1]}/`",
                    )

            is_canonical_lower_l1 = (
                len(parts) == 2 and parts[0] == "Lower" and parts[1] in LOWER_CANONICAL
            )
            if (
                len(parts) >= 2 and parts[0] in LAYERS and not is_canonical_lower_l1
                and not dirnames and not data_files and len(lean_files) == 1
            ):
                issue(
                    rel_path,
                    f"1-file leaf wrapper directory containing `{lean_files[0]}` (collapse or group into parallel `Data/`/`Inputs/` dir)",
                )

            frag = check_shard_dir(dp, lean_files, issue, root, min_shard_files, max_shard_median)
            if frag is not None:
                micro_dirs.append(frag)

            stems = [Path(f).stem for f in lean_files]
            block_digits = [m[1] for s in stems if (m := BLOCK_SHARD_STEM.fullmatch(s))]
            if block_digits:
                req_width = 4 if len(block_digits) >= 1000 else 3
                for d in block_digits:
                    if len(d) != req_width or (req_width == 3 and int(d) >= 1000):
                        issue(
                            rel_path / f"Block{d}.lean",
                            f"non-canonical Block shard name ({len(d)} digits, value {int(d)}; expected {req_width} digits for {len(block_digits)} blocks)",
                        )
            for s in stems:
                m_exact = SHARD_EXACT_STEM.fullmatch(s)
                if m_exact and len(m_exact[2]) < 2:
                    issue(rel_path / f"{s}.lean", f"1-digit shard index `{s}` (zero-pad to at least 2 digits)")
                else:
                    m_pfx = SHARD_PREFIXED_STEM.fullmatch(s)
                    if m_pfx and not BLOCK_SHARD_STEM.fullmatch(s):
                        min_w = 3 if m_pfx[2] == "Block" else 2
                        if len(m_pfx[3]) < min_w:
                            issue(
                                rel_path / f"{s}.lean",
                                f"under-padded shard index `{s}` (expected at least {min_w} digits)",
                            )
            for d in dirnames:
                m_dir = SHARD_EXACT_STEM.fullmatch(d)
                if m_dir and len(m_dir[2]) < 2:
                    issue(rel_path / d, f"1-digit shard directory `{d}` (zero-pad to at least 2 digits)")
            by_prefix = defaultdict(list)
            for s in stems:
                m = ALPHA_NUM_STEM.fullmatch(s)
                if m and m[1] != "Block" and not BK_STEM.fullmatch(s):
                    by_prefix[m[1]].append(m[2])
            zero_indexed_series = set()
            for pfx, digits_list in sorted(by_prefix.items()):
                widths = {len(d) for d in digits_list}
                if len(widths) > 1 and (pfx in CANONICAL_SHARD_SET or any(d.startswith("0") for d in digits_list)):
                    issue(rel_path, f"mixed shard digit widths for `{pfx}*` ({sorted(widths)} digits)")
                if len(digits_list) >= 2 and "0" in digits_list and any(len(d) == 1 for d in digits_list):
                    zero_indexed_series.add(pfx)
                    if not SHARD_EXACT_STEM.fullmatch(f"{pfx}0"):
                        issue(rel_path, f"0-indexed single-digit shard series `{pfx}0..` (zero-pad to at least 2 digits or move to dedicated `Part00..` subdir)")
            by_infix = defaultdict(list)
            for s in stems:
                for m_in in re.finditer(r"(\d+)", s):
                    ipfx, isuf = s[:m_in.start()], s[m_in.end():]
                    if ipfx and isuf and not re.fullmatch(r".*[NBKR]", ipfx):
                        by_infix[(ipfx, isuf)].append(m_in.group(1))
            for (ipfx, isuf), digits_list in sorted(by_infix.items()):
                if len(digits_list) >= 2 and "0" in digits_list and any(len(d) == 1 for d in digits_list):
                    issue(rel_path, f"0-indexed single-digit infix shard series `{ipfx}0{isuf}..` (move to dedicated `Part00..` subdir)")

            if "Certificates" not in parts:
                shard_stems = [
                    s for s in stems
                    if BLOCK_SHARD_STEM.fullmatch(s)
                    or SHARD_EXACT_STEM.fullmatch(s)
                    or SHARD_PREFIXED_STEM.fullmatch(s)
                    or AD_HOC_STEM.fullmatch(s)
                    or any(s.startswith(pfx) and s[len(pfx):].isdigit() for pfx in zero_indexed_series)
                ]
                non_shard_stems = [s for s in stems if s not in shard_stems]
                is_broad_dir = (
                    dp.name in BROAD_PARENT_DIRS
                    or B_DIR.fullmatch(dp.name) is not None
                    or K_DIR.fullmatch(dp.name) is not None
                    or len(non_shard_stems) >= 10
                )
                if len(shard_stems) >= 2 and len(non_shard_stems) >= 3 and is_broad_dir:
                    issue(
                        rel_path,
                        f"flat shard family ({len(shard_stems)} shards, e.g. `{shard_stems[0]}`) mixed with {len(non_shard_stems)} modules in broad directory (move shards into a dedicated subdirectory)",
                    )

            for name in data_files:
                file_rel = rel_dir / name
                if not (len(file_rel.parts) >= 3 and file_rel.parts[0] == "Lower" and file_rel.parts[1] == "Assets"):
                    issue(rel_path / name, "non-.lean asset must live under Lower/Assets/")

    facade = case.with_suffix(".lean")
    siblings = defaultdict(set)
    for path in files:
        if path != facade:
            siblings[path.parent].add(path.stem)
    for path in sorted(files):
        if path == facade:
            continue
        if has_stale_case_suffix(path, number, siblings[path.parent]):
            issue(path, f"stale case-number suffix `{number}` in module name")
        if SMASHED_STEM.search(path.stem):
            issue(path, f"smashed module name `{path.stem}` (use clean name or parallel `Data/`/`Inputs/` subdir)")
        if AD_HOC_STEM.fullmatch(path.stem):
            issue(path, f"ad-hoc split or placeholder module name `{path.stem}` (use semantic name or canonical `Part00`/`Block000` inside a dedicated subdirectory)")
    return micro_dirs


def check_case_reachability(facade, module, files, case_imports, issue):
    """Ensure every module under DiskCovering/N<n>/ is reachable from DiskCovering/N<n>.lean."""
    if module not in case_imports:
        return
    reachable = set()
    pending = [module]
    case_prefix = f"{module}."
    while pending:
        cur = pending.pop()
        if cur in reachable:
            continue
        reachable.add(cur)
        for imp in case_imports.get(cur, ()):
            if imp.startswith(case_prefix) and imp not in reachable:
                pending.append(imp)
    for path in sorted(files):
        if path != facade and ".".join(path.with_suffix("").parts) not in reachable:
            issue(path, f"orphan module unreachable from {facade}")


def check_forbidden_options(path, code, issue, *, is_shared=False):
    if "autoImplicit" in code:
        for match in AUTO_IMPLICIT_REDUNDANT.finditer(code):
            msg = "redundant `set_option autoImplicit false`" + (
                " in shared module" if is_shared else " (already set in lakefile.toml)"
            )
            issue(path, msg, code, match.start())
    if "linter." in code:
        for match in LINTER_FALSE.finditer(code):
            issue(path, f"forbidden `set_option {match[1]} false`", code, match.start())
    if is_shared and "maxHeartbeats" in code:
        for match in MAX_HEARTBEATS_ZERO.finditer(code):
            issue(path, "forbidden `set_option maxHeartbeats 0` in shared module", code, match.start())


def _branch_of_module(mod_name, case_prefix):
    if not mod_name.startswith(case_prefix):
        return None
    parts = mod_name.split(".")
    if len(parts) >= 5 and parts[2] == "Lower" and B_DIR.fullmatch(parts[3]):
        return parts[3]
    return None


def check_cross_branch_meta_imports(number, case_headers, mod_paths, issue):
    """Warn on cross-B<b> meta imports not backed by a branch-local public import chain."""
    case_prefix = f"DiskCovering.N{number}."
    stats = {"total": 0, "direct_pub": 0, "local_b_chain": 0, "unbacked": 0}
    for mod, hdr in sorted(case_headers.items()):
        my_b = _branch_of_module(mod, case_prefix)
        if not my_b:
            continue
        direct_pub = {name for _, mods, _, name in hdr if "public" in mods and "meta" not in mods}
        local_pub_cache = None

        def local_pub_closure():
            nonlocal local_pub_cache
            if local_pub_cache is not None:
                return local_pub_cache
            seen = set()
            q = deque(direct_pub)
            while q:
                cur = q.popleft()
                if cur in seen:
                    continue
                seen.add(cur)
                cur_b = _branch_of_module(cur, case_prefix)
                if cur_b is None and cur.startswith(case_prefix + "Lower."):
                    continue
                for _, mods, _, nxt in case_headers.get(cur, ()):
                    if "public" in mods and "meta" not in mods and nxt.startswith(case_prefix):
                        if cur_b is None or cur_b == my_b or _branch_of_module(nxt, case_prefix) == cur_b:
                            q.append(nxt)
            local_pub_cache = seen
            return seen

        path = mod_paths[mod]
        for off, mods, _, target in hdr:
            tb = _branch_of_module(target, case_prefix)
            if tb and tb != my_b and "meta" in mods and "public" not in mods:
                stats["total"] += 1
                if target in direct_pub:
                    stats["direct_pub"] += 1
                elif target in local_pub_closure():
                    stats["local_b_chain"] += 1
                else:
                    stats["unbacked"] += 1
                    issue(
                        path,
                        f"cross-{my_b} `meta import {target}` not backed by a `{my_b}/{tb}` `public import` chain",
                        warning=True,
                    )
    return stats


def check_file_health(path, full_path, code, header, issue, args, stats_bucket):
    """Check file size, import count, and `![...]` vector-literal ban."""
    sz = full_path.stat().st_size
    if sz > args.warn_file_bytes:
        stats_bucket["gt_warn_bytes"] += 1
    if sz > 2_000_000:
        stats_bucket["gt_2mb"] += 1
    if sz > args.error_file_bytes:
        stats_bucket["gt_err_bytes"] += 1
        issue(
            path,
            f"oversized module ({sz:,} bytes > {args.error_file_bytes:,} bytes error limit)",
        )
    elif sz > args.warn_file_bytes:
        issue(
            path,
            f"large module ({sz:,} bytes > {args.warn_file_bytes:,} bytes warning limit)",
            warning=True,
        )

    if len(header) > args.max_imports:
        stats_bucket["gt_max_imports"] += 1
        issue(
            path,
            f"excessive imports ({len(header)} > {args.max_imports})",
            warning=True,
        )

    vec_hits = list(iter_long_vec_lits(code, args.vec_limit))
    if vec_hits:
        stats_bucket["vec_files"] += 1
        stats_bucket["vec_hits"] += len(vec_hits)
        for off, cnt in vec_hits:
            issue(
                path,
                f"forbidden `![...]` (`Matrix.vecCons`) with {cnt} elements (>= {args.vec_limit}; Lean 4.36.0 VM O(2^e) hazard)",
                code,
                off,
            )


def check_unsafe_and_extern(path, code, issue, *, label=""):
    suffix = f" in {label}" if label else ""
    if "unsafe" in code:
        for match in UNSAFE_DECL.finditer(code):
            issue(path, f"forbidden `unsafe` declaration{suffix}", code, match.start())
    if "@[" in code and ("extern" in code or "implemented_by" in code):
        for match in EXTERN_ATTR.finditer(code):
            issue(path, f"forbidden `{match[0]}` attribute{suffix}", code, match.start())


def check_source(path, code, header, header_end, raw_source, has_crlf, facade, number, issue, public_scripts=(), all_modules=(), all_dirs=(), root=None, ns_cache=None):
    prefix = f"DiskCovering.N{number}."
    if has_crlf:
        issue(path, "CRLF line ending found (use LF)")
    check_whitespace_hygiene(path, raw_source, issue)
    for offset, modifiers, all_import, name in header:
        if name == "Mathlib":
            issue(path, "monolithic `import Mathlib` is forbidden (use targeted imports)", code, offset)
        parts = name.split(".")
        case = CASE.fullmatch(parts[1]) if len(parts) > 1 and parts[0] == "DiskCovering" else None
        if case and int(case[1]) != number:
            issue(path, f"cross-case import {name}", code, offset)
        if facade and (
            modifiers != ["public"] or all_import or not name.startswith(prefix)
            or name.removeprefix(prefix) not in EXPORTS
        ):
            issue(path, f"facade import must publicly re-export a standard entry: {name}", code, offset)
    for leak_off, snippet in iter_comment_leaks(raw_source, public_scripts):
        issue(path, f"research-repo path leak in comment: {snippet}", raw_source, leak_off)
    for ref_off, ref in iter_broken_dc_comment_refs(raw_source, all_modules, all_dirs, root, ns_cache):
        issue(path, f"non-existent module path `{ref}` cited in comment", raw_source, ref_off)
    if code.split("\n", 1)[0].rstrip() != "module":
        issue(path, "first line must be module")
    if facade and (not header or code[header_end:].strip()):
        issue(path, "facade must contain public imports and comments only", code, header_end)
    check_top_level_namespaces(path, code, issue)
    if "«" in code:
        code = re.sub(r"«[^»]*»", lambda match: "@" + re.sub(r"[^\n]", " ", match[0][1:]), code)
    if any(w in code for w in ("sorry", "admit", "axiom", "Float", "#print")):
        for match in FORBIDDEN.finditer(code):
            issue(path, f"forbidden command or placeholder: {' '.join(match[0].split())}", code, match.start())
    check_banned_decl_names(path, code, issue)
    check_unsafe_and_extern(path, code, issue)
    check_forbidden_options(path, code, issue, is_shared=False)
    if path.name != "RadiusBounds.lean" and "radius_bounds" in code:
        for match in DUP_RADIUS_BOUNDS.finditer(code):
            issue(path, "duplicate internal `theorem radius_bounds` outside Root/RadiusBounds.lean", code, match.start())
    natives = list(NATIVE.finditer(code)) if "native_decide" in code else []
    if not natives:
        return
    last_native_start = natives[-1].start()
    for opened in BARE_OPEN_CLASSICAL.finditer(code):
        if opened.start() < last_native_start:
            issue(path, "bare `open Classical` before `native_decide` (use `open scoped Classical`)", code, opened.start())
    for fan in FIN_CASES_FANOUT.finditer(code):
        issue(path, "`fin_cases ... <;> native_decide` fan-out (use single `native_decide`)", code, fan.start())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--case", type=int, metavar="N", help="check one staged case")
    selection.add_argument("--all", action="store_true", help="check all staged cases and shared modules")
    parser.add_argument("--repo", type=Path, default=ROOT, help="repository root (defaults to parent of scripts/)")
    parser.add_argument("--report-namespaces", action="store_true", help="print informational summary of namespace-vs-path mismatches")
    ns_group = parser.add_mutually_exclusive_group()
    ns_group.add_argument("--enforce-namespaces", action="store_true", default=True, help="enforce strict namespace-vs-path rules as errors (default: on)")
    ns_group.add_argument("--no-enforce-namespaces", dest="enforce_namespaces", action="store_false", help="skip strict namespace-vs-path errors")
    parser.add_argument("--vec-limit", type=int, default=16, help="ban ![...] with >= this many elements (default: 16)")
    parser.add_argument("--warn-file-bytes", type=int, default=1_000_000, help="warn on files larger than N bytes (default: 1000000)")
    parser.add_argument("--error-file-bytes", type=int, default=5_000_000, help="error on files larger than N bytes (default: 5000000)")
    parser.add_argument("--shard-dir-min-files", type=int, default=50, help="min .lean files in a dir before checking fragmentation (default: 50)")
    parser.add_argument("--shard-dir-max-median-bytes", type=int, default=5_000, help="warn when a large shard dir has median file size below N bytes (default: 5000)")
    parser.add_argument("--max-imports", type=int, default=100, help="warn when a single file exceeds N imports (default: 100)")
    parser.add_argument("--json-summary", type=Path, default=None, help="optional path to write machine-readable per-case summary JSON")
    parser.add_argument("--quiet", action="store_true", help="suppress individual error/warning lines and print summary only")
    args = parser.parse_args()

    root = args.repo.resolve()
    isolated_cases = isolated_root_cases(root)
    case_files = {}
    shared = []
    for path in sorted((root / "DiskCovering").rglob("*.lean")):
        relative = path.relative_to(root)
        part = relative.parts[1]
        match = CASE.fullmatch(Path(part).stem)
        if match:
            case_files.setdefault(int(match[1]), []).append(relative)
        elif part != "Results.lean":
            shared.append(relative)
    if args.case is not None and args.case not in case_files:
        parser.error(f"N{args.case} has no staged Lean sources")
    targets = sorted(case_files) if args.all else [args.case]
    need_ns = args.report_namespaces or args.enforce_namespaces or args.json_summary is not None

    incoming = Counter()
    all_imports = {}
    public_imports = {}
    completion_imports = {}
    case_headers = defaultdict(dict)
    mod_paths = {}
    ns_stats = defaultdict(lambda: [0, 0, 0, 0])  # [internal_total, mism, no_ns, import_only_internal]
    shared_ns_stats = [0, 0, 0, 0]  # [total_sub, top_layer_mism, dir_path_mism, no_ns]
    health_stats = defaultdict(lambda: {"gt_warn_bytes": 0, "gt_2mb": 0, "gt_err_bytes": 0, "gt_max_imports": 0, "vec_files": 0, "vec_hits": 0})
    precompiled_native = precompiled_native_modules(root)
    public_scripts = discover_public_scripts(root)
    all_module_paths = [
        p for p in [Path("DiskCovering.lean"), Path("DiskCovering/Results.lean"), *shared, *(
            path for files in case_files.values() for path in files
        )]
        if (root / p).is_file()
    ]
    all_modules = {".".join(p.with_suffix("").parts) for p in all_module_paths}
    all_dirs = set()
    for p in all_module_paths:
        for parent in p.parents:
            if parent.parts:
                all_dirs.add(".".join(parent.parts))
    ns_cache = {}
    errors = warnings = shared_axiom_prints = 0

    def issue(path, message, source="", offset=0, *, warning=False):
        nonlocal errors, warnings
        line = source.count("\n", 0, offset) + 1
        if warning:
            warnings += 1
        else:
            errors += 1
        if not args.quiet:
            print(f"{path}:{line}: {'warning' if warning else 'error'}: {message}")

    for path in all_module_paths:
        module_name = ".".join(path.with_suffix("").parts)
        part = path.parts[1] if len(path.parts) > 1 else ""
        match = CASE.fullmatch(Path(part).stem)
        number = int(match[1]) if match else None
        enforced = number in targets
        is_shared = number is None and path in shared
        is_top_repo = path in TOP_REPO_FILES
        facade = part.endswith(".lean") and number is not None
        check_this = enforced or ((is_shared or is_top_repo) and args.all)
        try:
            code, header, end, raw_source, has_crlf = inspect_full(
                root / path, check_this, facade, need_namespaces=need_ns
            )
        except ValueError as failure:
            issue(path, str(failure))
            continue
        incoming.update({name for _, _, _, name in header if name != module_name})
        if check_this:
            for offset, _, all_import, name in header:
                if all_import:
                    issue(path, f"`import all {name}` is forbidden", code, offset)
        if enforced:
            all_imports[module_name] = [name for _, _, _, name in header]
            case_headers[number][module_name] = header
            mod_paths[module_name] = path
            public_imports[module_name] = [
                name for _, modifiers, _, name in header if modifiers == ["public"]
            ]
            if module_name == f"DiskCovering.N{number}.Completion":
                completion_imports[module_name] = [
                    (modifiers, all_import, name) for _, modifiers, all_import, name in header
                ]
            check_source(path, code, header, end, raw_source, has_crlf, facade, number, issue, public_scripts, all_modules, all_dirs, root, ns_cache)
            if path.name == "NativeKernel.lean" or module_name in precompiled_native:
                for offset, _, _, name in header:
                    if name == "Mathlib" or name.startswith("Mathlib.") or name == "DiskCovering" or name.startswith("DiskCovering."):
                        issue(path, f"precompiled native kernel must not import `{name}` (pure Init/Std only)", code, offset)
            check_file_health(path, root / path, code, header, issue, args, health_stats[f"N{number}"])
            ns_code = code if len(code) == len(raw_source) or "namespace" not in raw_source else mask_trivia(raw_source)
            check_case_namespace(path, ns_code, number, issue, root)
            check_case_contract(path, ns_code, number, issue, isolated_cases)
            if need_ns:
                counted, is_mism, is_no_ns, is_imp_only = check_strict_namespace(
                    path, ns_code, end, number, False, False, issue, enforce=args.enforce_namespaces
                )
                if counted:
                    st = ns_stats[number]
                    st[0] += 1
                    st[1] += int(is_mism)
                    st[2] += int(is_no_ns)
                    st[3] += int(is_imp_only)
        elif is_shared and args.all:
            if has_crlf:
                issue(path, "CRLF line ending in shared module")
            check_whitespace_hygiene(path, raw_source, issue)
            if code.split("\n", 1)[0].rstrip() != "module":
                issue(path, "first line must be module")
            check_shared_names(path, raw_source, code, issue)
            my_layer = "Basic" if path.name == "Basic.lean" and len(path.parts) == 2 else path.parts[1]
            allowed_layers = SHARED_LAYER_ALLOWED_DEPS.get(my_layer)
            is_precomp = module_name in precompiled_native
            for offset, _, _, name in header:
                if name == "Mathlib":
                    issue(path, "monolithic `import Mathlib` in shared module", code, offset)
                if name == "DiskCovering" or name == "DiskCovering.Results" or name.startswith("DiskCovering.Results."):
                    issue(path, f"shared module must not import top-level `{name}`", code, offset)
                if is_precomp and (name == "Mathlib" or name.startswith("Mathlib.") or name == "DiskCovering" or name.startswith("DiskCovering.")):
                    issue(path, f"precompiled SharedNative module must not import `{name}` (pure Init/Std only)", code, offset)
                if allowed_layers is not None and name.startswith("DiskCovering."):
                    imp_parts = name.split(".")
                    imp_layer = imp_parts[1] if len(imp_parts) >= 2 else ""
                    if imp_layer in SHARED_LAYER_ALLOWED_DEPS and imp_layer != my_layer and imp_layer not in allowed_layers:
                        issue(path, f"shared layer cycle/violation: `{my_layer}` must not import `{imp_layer}` ({name})", code, offset)
            for leak_off, snippet in iter_comment_leaks(raw_source, public_scripts):
                issue(path, f"research-repo path leak in shared comment: {snippet}", raw_source, leak_off)
            for ref_off, ref in iter_broken_dc_comment_refs(raw_source, all_modules, all_dirs, root, ns_cache):
                issue(path, f"non-existent module path `{ref}` cited in shared comment", raw_source, ref_off)
            check_top_level_namespaces(path, code, issue)
            cleaned = re.sub(r"«[^»]*»", lambda m: "@" + re.sub(r"[^\n]", " ", m[0][1:]), code) if "«" in code else code
            for fm in FORBIDDEN.finditer(cleaned):
                if AXIOM_PRINT.fullmatch(fm[0]):
                    shared_axiom_prints += 1
                    issue(path, "#print axioms in shared module", code, fm.start())
                else:
                    issue(path, f"forbidden command or placeholder in shared module: {fm[0]}", code, fm.start())
            check_banned_decl_names(path, cleaned, issue)
            check_unsafe_and_extern(path, cleaned, issue, label="shared module")
            check_forbidden_options(path, cleaned, issue, is_shared=True)
            check_file_health(path, root / path, code, header, issue, args, health_stats["Shared"])
            if need_ns:
                ns_code = code if (len(code) == len(raw_source) or "namespace" not in raw_source) else mask_trivia(raw_source)
                counted, top_mism, dir_mism, _ = check_strict_namespace(
                    path, ns_code, end, None, True, False, issue, enforce=args.enforce_namespaces
                )
                if counted:
                    shared_ns_stats[0] += 1
                    shared_ns_stats[1] += int(top_mism)
                    shared_ns_stats[2] += int(dir_mism)
                    if not top_level_namespace_entries(ns_code):
                        shared_ns_stats[3] += 1
        elif is_top_repo and args.all:
            if has_crlf:
                issue(path, "CRLF line ending in top repo module")
            check_whitespace_hygiene(path, raw_source, issue)
            if code.split("\n", 1)[0].rstrip() != "module":
                issue(path, "first line must be module")
            for leak_off, snippet in iter_comment_leaks(raw_source, public_scripts):
                issue(path, f"research-repo path leak in top repo comment: {snippet}", raw_source, leak_off)
            for ref_off, ref in iter_broken_dc_comment_refs(raw_source, all_modules, all_dirs, root, ns_cache):
                issue(path, f"non-existent module path `{ref}` cited in top repo comment", raw_source, ref_off)
            check_top_level_namespaces(path, code, issue)
            cleaned = re.sub(r"«[^»]*»", lambda m: "@" + re.sub(r"[^\n]", " ", m[0][1:]), code) if "«" in code else code
            for fm in FORBIDDEN.finditer(cleaned):
                issue(path, f"forbidden command or placeholder in top repo module: {fm[0]}", code, fm.start())
            check_banned_decl_names(path, cleaned, issue)
            check_unsafe_and_extern(path, cleaned, issue, label="top repo module")
            check_forbidden_options(path, cleaned, issue, is_shared=False)
            check_file_health(path, root / path, code, header, issue, args, health_stats["TopRepo"])
            if need_ns:
                ns_code = code if (len(code) == len(raw_source) or "namespace" not in raw_source) else mask_trivia(raw_source)
                check_strict_namespace(
                    path, ns_code, end, None, False, True, issue, enforce=args.enforce_namespaces
                )

    shared_micro_dirs = []
    if args.all:
        for dirpath, dirnames, filenames in os.walk(root / "DiskCovering"):
            dirnames.sort()
            filenames.sort()
            dp = Path(dirpath)
            rel = dp.relative_to(root)
            if len(rel.parts) >= 2 and CASE.fullmatch(rel.parts[1]):
                continue
            lean_files = [f for f in filenames if f.endswith(".lean")]
            frag = check_shard_dir(dp, lean_files, issue, root, args.shard_dir_min_files, args.shard_dir_max_median_bytes)
            if frag is not None:
                shared_micro_dirs.append(frag)

    summary_cases = {}
    for number in targets:
        case = Path("DiskCovering") / f"N{number}"
        facade = case.with_suffix(".lean")
        module = f"DiskCovering.N{number}"
        lower_prefix = f"{module}.Lower."
        pending = list(public_imports.get(module, ()))
        seen = set()
        while pending:
            imported = pending.pop()
            if imported in seen:
                continue
            seen.add(imported)
            if imported.startswith(lower_prefix):
                issue(facade, f"facade publicly exposes internal Lower module: {imported}")
            pending.extend(public_imports.get(imported, ()))
        for imported in public_imports.get(f"{module}.Completion", ()):
            if imported.startswith(lower_prefix):
                issue(case / "Completion.lean", f"Completion.lean directly publicly imports internal Lower module: {imported}")
        if facade not in case_files[number]:
            issue(case.with_suffix(".lean"), "missing case facade")
        config_rel = case / "Configuration.lean"
        if config_rel not in case_files[number]:
            issue(config_rel, "missing Configuration.lean")
        upper_cover = case / "Upper" / "Cover.lean"
        lower_bound = case / "Lower" / "Bound.lean"
        radius_bounds = case / "Root" / "RadiusBounds.lean"
        if radius_bounds not in case_files[number]:
            issue(radius_bounds, "missing Root/RadiusBounds.lean")
        if number in isolated_cases and (case / "Root" / "Isolation.lean") not in case_files[number]:
            issue(case / "Root" / "Isolation.lean", "isolated-root case missing Root/Isolation.lean")
        completion_rel = case / "Completion.lean"
        if upper_cover not in case_files[number]:
            issue(upper_cover, "missing uniform Upper/Cover.lean entrypoint")
        if lower_bound not in case_files[number]:
            issue(lower_bound, "missing uniform Lower/Bound.lean entrypoint")
        if completion_rel not in case_files[number]:
            issue(completion_rel, "missing Completion.lean")
        elif f"{module}.Completion" in completion_imports:
            comp_hdr = completion_imports[f"{module}.Completion"]
            if not any(
                name == f"{module}.Upper.Cover" and modifiers == ["public"] and not all_import
                for modifiers, all_import, name in comp_hdr
            ):
                issue(completion_rel, f"Completion.lean must publicly import {module}.Upper.Cover")
            if not any(
                name == f"{module}.Lower.Bound" and "public" not in modifiers and "meta" not in modifiers and not all_import
                for modifiers, all_import, name in comp_hdr
            ):
                issue(completion_rel, f"Completion.lean must privately import {module}.Lower.Bound")
        files = case_files[number]
        micro_dirs = check_case_structure(
            case, number, files, issue, root=root,
            min_shard_files=args.shard_dir_min_files,
            max_shard_median=args.shard_dir_max_median_bytes,
        )
        check_case_reachability(facade, module, files, all_imports, issue)
        cross_b_stats = check_cross_branch_meta_imports(number, case_headers[number], mod_paths, issue)
        named = {case / Path(*path.parts[2 : index + 1]) for path in files
                 for index in range(2, len(path.parts)) if HISTORY.search(Path(path.parts[index]).stem)}
        for path in sorted(named):
            issue(path, "process or historical module name")
        nbk_bad = set()
        nbk_warn = set()
        for path in files:
            if len(path.parts) > 3 and path.parts[2] == "Lower":
                lower_child = Path(path.parts[3]).stem
                if VERSIONED_BK_STRICT.match(lower_child):
                    nbk_bad.add((case / "Lower" / path.parts[3], "non-canonical versioned Lower/B<b> name (use B<b>/)"))
                if len(path.parts) > 4 and B_DIR.fullmatch(path.parts[3]):
                    b_child = path.parts[4]
                    b_stem = Path(b_child).stem
                    if VERSIONED_BK_STRICT.match(b_stem):
                        nbk_bad.add((case / "Lower" / path.parts[3] / b_child, "non-canonical versioned B<b>/K<k> name (use K<k>/)"))
                    elif len(path.parts) > 5 and b_child in BARE_CARDINAL_K_DIRS:
                        nbk_bad.add((case / "Lower" / path.parts[3] / b_child, "non-canonical bare cardinal directory inside B<b>/ (use K<k>/)"))
                for idx in range(3, len(path.parts) - 1):
                    seg = path.parts[idx]
                    if VERSIONED_BK.match(seg):
                        target_path = case / Path(*path.parts[2 : idx + 1])
                        if not any(target_path == bp for bp, _ in nbk_bad):
                            nbk_bad.add((target_path, f"versioned/process-suffixed B/K directory `{seg}` under Lower/"))
        for path, msg in sorted(nbk_bad):
            issue(path, msg)
        for path, msg in sorted(nbk_warn):
            issue(path, msg, warning=True)
        for path in sorted(files):
            if path.name == "NativeKernel.lean" and path != case / "Lower" / "NativeKernel.lean":
                issue(path, f"NativeKernel.lean must live at {case / 'Lower' / 'NativeKernel.lean'}")
        sizes = {path: (root / path).stat().st_size for path in files}
        biggest = max(sizes, key=sizes.get)
        groups = Counter(path.parts[2] if len(path.parts) > 2 else "facade" for path in files)
        breakdown = ", ".join(f"{group}={groups[group]}" for group in sorted(groups))
        print(f"N{number}: {len(files)} modules ({breakdown}), largest {sizes[biggest]:,} bytes ({biggest})")
        if args.report_namespaces or args.enforce_namespaces:
            tot, mism, no_ns, imp_only = ns_stats[number]
            print(f"  N{number} namespaces: {mism + no_ns}/{tot} non-conforming ({mism} mismatch, {no_ns} un-namespaced, {imp_only} import-only internal)")
        summary_cases[f"N{number}"] = {
            "modules": len(files),
            "largest_bytes": sizes[biggest],
            "largest_file": str(biggest),
            "ns_internal_total": ns_stats[number][0],
            "ns_mismatch": ns_stats[number][1],
            "ns_unnamespaced": ns_stats[number][2],
            "import_only_internal": ns_stats[number][3],
            "cross_b_meta": cross_b_stats,
            "micro_dirs": micro_dirs,
            **health_stats[f"N{number}"],
        }

    unused = [path for path in shared if not incoming[".".join(path.with_suffix("").parts)]]
    if args.all:
        for u in unused:
            issue(u, "unused shared module with zero direct source imports")
    print(f"Shared modules with zero direct source imports: {len(unused)}/{len(shared)} (all staged sources)")
    if args.all:
        print(f"Shared #print axioms commands: {shared_axiom_prints}")
        if args.report_namespaces or args.enforce_namespaces:
            print(
                f"Shared namespaces: {shared_ns_stats[2] + shared_ns_stats[3]}/{shared_ns_stats[0]} non-conforming "
                f"({shared_ns_stats[2]} dir mismatch, {shared_ns_stats[3]} un-namespaced; {shared_ns_stats[1]} top-layer mismatch)"
            )
    if args.report_namespaces or args.enforce_namespaces:
        tot = sum(v[0] for v in ns_stats.values())
        mism = sum(v[1] for v in ns_stats.values())
        no_ns = sum(v[2] for v in ns_stats.values())
        print(f"Namespace-vs-path summary (cases): {mism + no_ns}/{tot} non-conforming ({mism} mismatch, {no_ns} un-namespaced)")
    print(f"Style check: {errors} error(s), {warnings} warning(s)")

    if args.json_summary is not None:
        payload = {
            "repo": str(root),
            "errors": errors,
            "warnings": warnings,
            "shared": {
                "total": len(shared),
                "unused": len(unused),
                "axiom_prints": shared_axiom_prints,
                "ns_total": shared_ns_stats[0],
                "ns_top_layer_mismatch": shared_ns_stats[1],
                "ns_dir_path_mismatch": shared_ns_stats[2],
                "ns_unnamespaced": shared_ns_stats[3],
                "micro_dirs": shared_micro_dirs,
                **health_stats["Shared"],
            },
            "cases": summary_cases,
        }
        args.json_summary.parent.mkdir(parents=True, exist_ok=True)
        args.json_summary.write_text(json.dumps(payload, indent=2), encoding="utf-8")

    return int(errors != 0)


if __name__ == "__main__":
    raise SystemExit(main())
