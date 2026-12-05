#!/usr/bin/env python3
"""Read-only source checks for the Lean 4.36 public repository (zero exemptions)."""

import argparse
from collections import Counter
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
CASE = re.compile(r"N([1-9][0-9]*)")
LAYERS = {"Root", "Upper", "Lower"}
TOP_FILES = {"Configuration.lean", "Completion.lean"}
TOP_REPO_FILES = {Path("DiskCovering.lean"), Path("DiskCovering/Results.lean")}
EXPORTS = {"Configuration", "Root.RadiusBounds", "Upper", "Upper.Bound", "Upper.Cover", "Completion"}
HISTORY = re.compile(r"Stage\d+|Legacy|Round\d+|Cloud(?![a-z])|CP\d+|MoreCards|MoreInvoices|Tests?(?![a-z])")
NBK_LOWER_BAD = re.compile(
    r"^(?:B\d+(?:Actual|Clean|New|V\d+)|K\d+(?:Actual|Clean|New|V\d+)|"
    r"(?:Fourteen|Fifteen|Sixteen|Seventeen|Eighteen|Nineteen|Twenty)(?:[A-Z].*|$))"
)
NBK_B_CHILD_BAD = re.compile(
    r"^(?:K\d+(?:Actual|Clean|New|V\d+)|"
    r"(?:Eight|Nine|Ten|Eleven|Twelve|Thirteen)(?:[A-Z].*|$))"
)
B_DIR = re.compile(r"^B\d+$")
TRIVIA = re.compile(r'/\-|--|«[^»]*»|r(?<![\w\']r)(?P<hashes>\#*)"|"')
BLOCK = re.compile(r'/\-|-\/')
STRING_END = re.compile(r'\\[\s\S]|"')
IDENT = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)"
MODULE = rf"{IDENT}(?:\.{IDENT})*"
IMPORT = re.compile(rf"\s*((?:(?:public|meta|private)\s+)*)import\s+(?:(all)\s+)?({MODULE})")
FORBIDDEN = re.compile(r"(?<![\w'.!?])(?:sorry|admit|axiom|Float)(?![\w'!?])|#print\s+axioms\b")
AXIOM_PRINT = re.compile(r"#print\s+axioms\b")
BARE_OPEN_CLASSICAL = re.compile(
    r"(?<![\w'.!?])open\b(?!\s+scoped\b)(?:[^\S\n]+|\n[ \t]+)"
    rf"(?:{MODULE}(?:[^\S\n]+|\n[ \t]+))*"
    r"(?:_root_\.)?Classical(?![\w'.!?])"
)
NATIVE = re.compile(r"(?<![\w'.!?])native_decide(?![\w'!?])")
FIN_CASES_FANOUT = re.compile(
    r"(?<![\w'.!?])fin_cases\b[^;\n]*<\s*;\s*>\s*(?:[^;\n]*<\s*;\s*>\s*)*native_decide(?![\w'!?])"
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
    rf"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:public|private|protected|noncomputable)[ \t]+)*"
    rf"(?:(namespace)[ \t]+({MODULE})|(section)(?:[ \t]+({IDENT}))?|(mutual)\b|(end)(?:[ \t]+({MODULE}))?)"
    r"(?=[ \t]*(?:--|$|/-|\r?\n|\Z))",
    re.MULTILINE,
)
DUP_RADIUS_BOUNDS = re.compile(r"^[ \t]*(?:(?:public|private|protected)\s+)*(?:theorem|lemma)\s+radius_bounds\b", re.MULTILINE)
LEAK_RE = re.compile(r"(?:cases/\d+/|theory/|Lean4/|\b[a-zA-Z0-9_]+\.py\b)")
PUBLIC_SCRIPTS = {
    "audit_axioms.py", "check_results_consistency.py", "check_public_style.py",
    "repo_stats.py", "build_pdf.py", "fix_meta_imports.py",
}
COMMENT_TOK = re.compile(r'/\-|--|r\#*"|"|«')


def mask_trivia(source, *, partial=False):
    """Mask comments and literals while preserving source offsets."""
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
        hidden = re.sub(r"[^\n]", " ", source[start:end])
        pieces.append(hidden if token in {"/-", "--"} else "@" + hidden[1:])
    pieces.append(source[end:])
    return "".join(pieces)


def iter_comment_leaks(source):
    """Yield (offset, snippet) for internal research-repo paths appearing in comments."""
    if not (".py" in source or "cases/" in source or "theory/" in source or "Lean4/" in source):
        return
    if not LEAK_RE.search(source):
        return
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
            chunk = source[start:c_end]
            if LEAK_RE.search(chunk) and not any(pub in chunk for pub in PUBLIC_SCRIPTS):
                yield start, chunk.strip()[:80]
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
            chunk = source[start:k]
            if LEAK_RE.search(chunk) and not any(pub in chunk for pub in PUBLIC_SCRIPTS):
                yield start, chunk.strip().splitlines()[0][:80]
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


def imports(code):
    module = re.match(r"\s*module\b", code)
    end = module.end() if module else 0
    header = []
    while match := IMPORT.match(code, end):
        modifiers, all_import, name = match.groups()
        header.append((match.start(3), modifiers.split(), all_import, name.replace("«", "").replace("»", "")))
        end = match.end()
    return header, end


def inspect_full(path, check_body, facade):
    raw_bytes = path.read_bytes()
    has_crlf = b"\r\n" in raw_bytes
    source = raw_bytes.decode("utf-8")
    if check_body:
        has_placeholder = any(word in source for word in ("sorry", "admit", "axiom", "#print"))
        has_native_pair = "native_decide" in source and ("Classical" in source or "fin_cases" in source)
        has_dup_rb = "radius_bounds" in source and path.name != "RadiusBounds.lean"
        has_auto_imp = "autoImplicit false" in source
        has_linter_false = "linter." in source and "false" in source
        has_bare_ns = "namespace" in source and bool(BARE_NS_CANDIDATE.search(source))
        has_max_hb0 = "maxHeartbeats" in source and bool(MAX_HEARTBEATS_ZERO.search(source))
        if (
            facade or has_placeholder or has_native_pair or has_dup_rb
            or has_auto_imp or has_linter_false or has_bare_ns or has_max_hb0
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


def check_top_level_namespaces(path, code, issue):
    """Ensure no file opens a truly top-level bare namespace outside DiskCovering.*."""
    scopes = []
    for match in SCOPE_CMD.finditer(code):
        ns_kw, ns_arg, sec_kw, sec_arg, mut_kw, end_kw, end_arg = match.groups()
        if ns_kw:
            parts = ns_arg.replace("«", "").replace("»", "").split(".")
            active_ns = any(kind == "ns" for kind, _ in scopes)
            if (not active_ns and parts[0] != "DiskCovering") or (
                parts[0] == "_root_" and (len(parts) < 2 or parts[1] != "DiskCovering")
            ):
                issue(path, f"top-level bare `namespace {ns_arg}` outside `DiskCovering.*`", code, match.start())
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


def check_forbidden_options(path, code, issue, *, is_shared=False):
    for match in AUTO_IMPLICIT_REDUNDANT.finditer(code):
        msg = "redundant `set_option autoImplicit false`" + (
            " in shared module" if is_shared else " (already set in lakefile.toml)"
        )
        issue(path, msg, code, match.start())
    for match in LINTER_FALSE.finditer(code):
        issue(path, f"forbidden `set_option {match[1]} false`", code, match.start())
    if is_shared:
        for match in MAX_HEARTBEATS_ZERO.finditer(code):
            issue(path, "forbidden `set_option maxHeartbeats 0` in shared module", code, match.start())


def check_source(path, code, header, header_end, raw_source, has_crlf, facade, number, issue):
    prefix = f"DiskCovering.N{number}."
    if has_crlf:
        issue(path, "CRLF line ending found (use LF)")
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
    for leak_off, snippet in iter_comment_leaks(raw_source):
        issue(path, f"research-repo path leak in comment: {snippet}", raw_source, leak_off)
    if code.split("\n", 1)[0].rstrip() != "module":
        issue(path, "first line must be module")
    if facade and (not header or code[header_end:].strip()):
        issue(path, "facade must contain public imports and comments only", code, header_end)
    check_top_level_namespaces(path, code, issue)
    if "«" in code:
        code = re.sub(r"«[^»]*»", lambda match: "@" + re.sub(r"[^\n]", " ", match[0][1:]), code)
    for match in FORBIDDEN.finditer(code):
        issue(path, f"forbidden command or placeholder: {' '.join(match[0].split())}", code, match.start())
    check_forbidden_options(path, code, issue, is_shared=False)
    if path.name != "RadiusBounds.lean":
        for match in DUP_RADIUS_BOUNDS.finditer(code):
            issue(path, "duplicate internal `theorem radius_bounds` outside Root/RadiusBounds.lean", code, match.start())
    native = NATIVE.search(code)
    if native is None:
        return
    for opened in BARE_OPEN_CLASSICAL.finditer(code):
        if opened.start() < native.start():
            issue(path, "bare `open Classical` before `native_decide` (use `open scoped Classical`)", code, opened.start())
    for fan in FIN_CASES_FANOUT.finditer(code):
        issue(path, "`fin_cases ... <;> native_decide` fan-out (use single `native_decide`)", code, fan.start())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--case", type=int, metavar="N", help="check one staged case")
    selection.add_argument("--all", action="store_true", help="check all staged cases")
    parser.add_argument("--strict-names", action="store_true", help="deprecated no-op alias (all staged cases are strictly checked)")
    parser.add_argument("--strict-nbk", action="store_true", help="deprecated no-op alias (canonical Lower/B<b>/K<k> naming is always enforced)")
    args = parser.parse_args()

    case_files = {}
    shared = []
    for path in sorted((ROOT / "DiskCovering").rglob("*.lean")):
        relative = path.relative_to(ROOT)
        part = relative.parts[1]
        match = CASE.fullmatch(Path(part).stem)
        if match:
            case_files.setdefault(int(match[1]), []).append(relative)
        elif part != "Results.lean":
            shared.append(relative)
    if args.case is not None and args.case not in case_files:
        parser.error(f"N{args.case} has no staged Lean sources")
    targets = sorted(case_files) if args.all else [args.case]

    incoming = Counter()
    public_imports = {}
    completion_imports = {}
    errors = warnings = shared_axiom_prints = 0

    def issue(path, message, source="", offset=0, *, warning=False):
        nonlocal errors, warnings
        line = source.count("\n", 0, offset) + 1
        if warning:
            warnings += 1
        else:
            errors += 1
        print(f"{path}:{line}: {'warning' if warning else 'error'}: {message}")

    for path in [Path("DiskCovering.lean"), Path("DiskCovering/Results.lean"), *shared, *(
        path for files in case_files.values() for path in files
    )]:
        module_name = ".".join(path.with_suffix("").parts)
        part = path.parts[1] if len(path.parts) > 1 else ""
        match = CASE.fullmatch(Path(part).stem)
        number = int(match[1]) if match else None
        enforced = number in targets
        is_shared = number is None and path in shared
        is_top_repo = path in TOP_REPO_FILES
        facade = part.endswith(".lean")
        try:
            code, header, end, raw_source, has_crlf = inspect_full(
                ROOT / path, enforced or ((is_shared or is_top_repo) and args.all), facade
            )
        except ValueError as failure:
            issue(path, str(failure))
            continue
        incoming.update({name for _, _, _, name in header if name != module_name})
        if enforced:
            public_imports[module_name] = [
                name for _, modifiers, _, name in header if modifiers == ["public"]
            ]
            if module_name == f"DiskCovering.N{number}.Completion":
                completion_imports[module_name] = [
                    (modifiers, all_import, name) for _, modifiers, all_import, name in header
                ]
            check_source(path, code, header, end, raw_source, has_crlf, facade, number, issue)
        elif is_shared and args.all:
            if has_crlf:
                issue(path, "CRLF line ending in shared module")
            for offset, _, _, name in header:
                if name == "Mathlib":
                    issue(path, "monolithic `import Mathlib` in shared module", code, offset)
            for leak_off, snippet in iter_comment_leaks(raw_source):
                issue(path, f"research-repo path leak in shared comment: {snippet}", raw_source, leak_off)
            check_top_level_namespaces(path, code, issue)
            cleaned = re.sub(r"«[^»]*»", lambda m: "@" + re.sub(r"[^\n]", " ", m[0][1:]), code) if "«" in code else code
            for fm in FORBIDDEN.finditer(cleaned):
                if AXIOM_PRINT.fullmatch(fm[0]):
                    shared_axiom_prints += 1
                    issue(path, "#print axioms in shared module", code, fm.start())
                else:
                    issue(path, f"forbidden command or placeholder in shared module: {fm[0]}", code, fm.start())
            check_forbidden_options(path, cleaned, issue, is_shared=True)
        elif is_top_repo and args.all:
            check_top_level_namespaces(path, code, issue)
            check_forbidden_options(path, code, issue, is_shared=False)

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
        if number >= 3:
            upper_cover = case / "Upper" / "Cover.lean"
            lower_bound = case / "Lower" / "Bound.lean"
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
                    name == f"{module}.Upper.Cover" and "meta" not in modifiers and not all_import
                    for modifiers, all_import, name in comp_hdr
                ):
                    issue(completion_rel, f"Completion.lean must import {module}.Upper.Cover")
                if not any(
                    name == f"{module}.Lower.Bound" and "public" not in modifiers and "meta" not in modifiers and not all_import
                    for modifiers, all_import, name in comp_hdr
                ):
                    issue(completion_rel, f"Completion.lean must privately import {module}.Lower.Bound")
        if (ROOT / case).is_dir():
            for entry in sorted((ROOT / case).iterdir()):
                if entry.name == ".DS_Store" and entry.is_file():
                    continue
                if not (entry.name in LAYERS and entry.is_dir() or entry.name in TOP_FILES and entry.is_file()):
                    issue(entry.relative_to(ROOT), "unexpected case top-level entry")
        files = case_files[number]
        named = {case / Path(*path.parts[2 : index + 1]) for path in files
                 for index in range(2, len(path.parts)) if HISTORY.search(Path(path.parts[index]).stem)}
        for path in sorted(named):
            issue(path, "process or historical module name")
        nbk_bad = set()
        for path in files:
            if len(path.parts) > 3 and path.parts[2] == "Lower":
                lower_child = Path(path.parts[3]).stem
                if NBK_LOWER_BAD.match(lower_child):
                    nbk_bad.add((case / "Lower" / path.parts[3], "non-canonical Lower/B<b> branch name (use B<b>/)"))
                if len(path.parts) > 4 and B_DIR.fullmatch(path.parts[3]):
                    b_child = Path(path.parts[4]).stem
                    if NBK_B_CHILD_BAD.match(b_child):
                        nbk_bad.add((case / "Lower" / path.parts[3] / path.parts[4], "non-canonical B<b>/K<k> branch name (use K<k>/)"))
        for path, msg in sorted(nbk_bad):
            issue(path, msg)
        for path in sorted(files):
            if path.name == "NativeKernel.lean" and path != case / "Lower" / "NativeKernel.lean":
                issue(path, f"NativeKernel.lean must live at {case / 'Lower' / 'NativeKernel.lean'}")
        sizes = {path: (ROOT / path).stat().st_size for path in files}
        biggest = max(sizes, key=sizes.get)
        groups = Counter(path.parts[2] if len(path.parts) > 2 else "facade" for path in files)
        breakdown = ", ".join(f"{group}={groups[group]}" for group in sorted(groups))
        print(f"N{number}: {len(files)} modules ({breakdown}), largest {sizes[biggest]:,} bytes ({biggest})")

    unused = [path for path in shared if not incoming[".".join(path.with_suffix("").parts)]]
    if args.all:
        for u in unused:
            issue(u, "unused shared module with zero direct source imports")
    print(f"Shared modules with zero direct source imports: {len(unused)}/{len(shared)} (all staged sources)")
    if args.all:
        print(f"Shared #print axioms commands: {shared_axiom_prints}")
    print(f"Style check: {errors} error(s), {warnings} warning(s)")
    return int(errors != 0)


if __name__ == "__main__":
    raise SystemExit(main())
