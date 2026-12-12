#!/usr/bin/env python3
"""Add Lean 4.36.0 meta imports for native decisions in selected DiskCovering cases."""

import argparse
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from functools import cache
from graphlib import CycleError, TopologicalSorter
from pathlib import Path
import re
import stat
from tempfile import TemporaryDirectory


CASE = re.compile(r"DiskCovering\.N([1-9][0-9]*)(?:\.|$)")
NAME_PART = r"(?:[^\W\d]|_)[\w']*|«[^»\n]+»"
NAME = re.compile(rf"(?:{NAME_PART})(?:\.(?:{NAME_PART}))*")
IMPORT_COMPONENT = re.compile(NAME_PART)
HEADER_TOKEN = re.compile(rf"/-!|/--|/-|--[^\n]*|{NAME.pattern}|[^\s]")
BLOCK_DELIMITER = re.compile(r"/-|-/")
FIRST_LINE_MODULE = re.compile(r"module(?=\s|/-|--|$)")
NATIVE_BODY_TOKEN = re.compile(
    r'(?P<comment>/-)|(?P<line>--[^\n]*)'
    r'|(?P<raw>(?<![\w\'])r(?P<hashes>\#*)")'
    r'|(?P<literal>"(?:[^"\\]|\\[\s\S])*"|«[^»]*»|(?<![\w\'])\'(?:[^\'\\\n]|\\.)\')'
    r"|(?<![\w'.])(?P<native>native_decide|decide\s+\+\s*native)(?![\w'.])"
)


@dataclass(frozen=True)
class Import:
    name: str
    directive_start: int
    name_start: int
    name_end: int
    meta: bool


@dataclass(frozen=True)
class Header:
    module: bool
    start: int
    body: int | None
    imports: tuple[Import, ...]


def block_comment_end(text: str, start: int, module: str) -> int:
    depth = 1
    for delim in BLOCK_DELIMITER.finditer(text, start + 2):
        depth += 1 if delim[0] == "/-" else -1
        if depth == 0:
            return delim.end()
    raise ValueError(f"unterminated block comment in {module}")


def import_components(name: str) -> list[str]:
    return [part.removeprefix("«").removesuffix("»") for part in IMPORT_COMPONENT.findall(name)]


def header_tokens(lines: Iterable[str]) -> Iterator[tuple[str, int, int]]:
    """Tokenize lazily so indexing the graph reads only each import header."""
    depth, base = 0, 0
    for line in lines:
        pos = 0
        while True:
            pattern = BLOCK_DELIMITER if depth else HEADER_TOKEN
            match = pattern.search(line, pos)
            if match is None:
                break
            pos = match.end()
            word = match[0]
            if word == "/-":
                depth += 1
            elif depth:
                depth -= 1
            elif not word.startswith("--"):
                yield word, base + match.start(), base + pos
        base += len(line)


def read_header(lines: Iterable[str]) -> Header:
    tokens = header_tokens(lines)
    token = next(tokens, None)
    start = token[1] if token else 0
    has_module = bool(token and token[0] == "module")
    if has_module:
        token = next(tokens, None)
    if token and token[0] == "prelude":
        token = next(tokens, None)
    imports = []
    while token:
        directive_start = token[1]
        if token[0] == "public":
            token = next(tokens, None)
        meta = bool(token and token[0] == "meta")
        if meta:
            token = next(tokens, None)
        if not token or token[0] != "import":
            return Header(has_module, start, directive_start, tuple(imports))
        token = next(tokens, None)
        if token and token[0] == "all":
            token = next(tokens, None)
        if token is None or not NAME.fullmatch(token[0]):
            raise ValueError("invalid Lean import header")
        name, name_start, name_end = token
        imports.append(Import(name, directive_start, name_start, name_end, meta))
        token = next(tokens, None)
    return Header(has_module, start, None, tuple(imports))


def case_of(module: str) -> int | None:
    match = CASE.match(module)
    return int(match[1]) if match else None


def module_path(root: Path, module: str) -> Path:
    return root.joinpath(*module.split(".")).with_suffix(".lean")


def project_import(module: str) -> bool:
    return module == "DiskCovering" or module.startswith("DiskCovering.")


def has_native_decision(text: str, start: int, module: str) -> bool:
    pos = start
    while match := NATIVE_BODY_TOKEN.search(text, pos):
        pos = match.end()
        if match["comment"]:
            pos = block_comment_end(text, match.start(), module)
        elif match["raw"]:
            closing = '"' + match["hashes"]
            stop = text.find(closing, pos)
            if stop < 0:
                raise ValueError(f"unterminated raw string in {module}")
            pos = stop + len(closing)
        elif match["native"]:
            return True
    return False


def case_sources(repo: Path, cases: set[int]) -> dict[str, Path]:
    sources = {}
    for case in sorted(cases):
        root = repo / "DiskCovering" / f"N{case}"
        paths = [*sorted(root.rglob("*.lean"))]
        facade = root.with_suffix(".lean")
        if facade.is_file():
            paths.append(facade)
        if not paths:
            raise ValueError(f"N{case}: no case sources in {repo}")
        for path in paths:
            name = ".".join(path.relative_to(repo).with_suffix("").parts)
            sources[name] = path
    return sources


def project_dependencies(repo: Path, modules: dict[str, Path]) -> dict[str, Header]:
    project_root = repo / "DiskCovering"
    pending = [*modules.items()]
    headers = {}
    while pending:
        name, path = pending.pop()
        if name in headers:
            continue
        if not path.resolve().is_relative_to(project_root) or not path.is_file():
            raise ValueError(f"missing or invalid project source for {name}: {path}")
        with path.open(encoding="utf-8", newline="") as handle:
            if not FIRST_LINE_MODULE.match(handle.readline()):
                raise ValueError(f"{path}: module must appear at the start of the first line")
            handle.seek(0)
            try:
                header = read_header(handle)
            except ValueError as exc:
                raise ValueError(f"{path}: {exc}") from exc
        headers[name] = header
        owner = case_of(name)
        for dep in header.imports:
            if not project_import(dep.name):
                continue
            if dep.name in {"DiskCovering", "DiskCovering.Results"}:
                raise ValueError(f"{name} imports project umbrella {dep.name}")
            target_owner = case_of(dep.name)
            if target_owner is not None and target_owner != owner:
                raise ValueError(f"{name} has cross-case import {dep.name}")
            pending.append((dep.name, module_path(repo, dep.name)))
    return headers


def needed_imports(repo: Path, cases: set[int]) -> Iterator[tuple[Path, tuple[str, ...]]]:
    modules = case_sources(repo, cases)
    headers = project_dependencies(repo, modules)
    graph = {
        name: tuple(dep.name for dep in header.imports if project_import(dep.name))
        for name, header in headers.items()
    }
    try:
        tuple(TopologicalSorter(graph).static_order())
    except CycleError as exc:
        raise ValueError("project import cycle: " + " -> ".join(exc.args[1])) from exc

    @cache
    def closure(name: str) -> frozenset[str]:
        return frozenset((name,)).union(*(closure(dep) for dep in graph[name]))

    for name, path in modules.items():
        header = headers[name]
        if not graph[name] or header.body is None:
            continue
        source = read_source(path)
        if not has_native_decision(source, header.body, name):
            continue
        covered = frozenset().union(*(
            closure(dep.name) for dep in header.imports if dep.meta and dep.name in headers
        ))
        remaining = set(graph[name]) - covered
        # Meta imports load IR throughout their import closure, including private
        # edges. Select the maximal direct roots to cover that closure without
        # importing a new module name or loading the same branch explicitly twice.
        additions = tuple(dep for dep in dict.fromkeys(graph[name]) if dep in remaining and not any(
            dep in closure(other) for other in remaining - {dep}
        ))
        if additions:
            yield path, additions


def read_source(path: Path) -> str:
    with path.open(encoding="utf-8", newline="") as handle:
        return handle.read()


def add_imports(source: str, path: Path, additions: tuple[str, ...]) -> str:
    header = read_header((source,))
    existing = {dep.name for dep in header.imports if dep.meta}
    additions = tuple(name for name in additions if name not in existing)
    if not additions:
        return source
    offset = header.imports[-1].name_end
    # Leave same-line comments on their original import, even when a block
    # comment continues onto a later line.
    while offset < len(source):
        if source[offset] in " \t":
            offset += 1
        elif source.startswith(("/-!", "/--"), offset):
            break
        elif source.startswith("/-", offset):
            offset = block_comment_end(source, offset, str(path))
        elif source.startswith("--", offset):
            end = source.find("\n", offset)
            offset = len(source) if end < 0 else end + 1
            break
        elif source.startswith("\r\n", offset):
            offset += 2
            break
        elif source[offset] == "\n":
            offset += 1
            break
        else:
            break
    newline = "\r\n" if "\r\n" in source else "\n"
    prefix = "" if source[:offset].endswith("\n") else newline
    lines = "".join(f"meta import {name}{newline}" for name in additions)
    return source[:offset] + prefix + lines + source[offset:]


def write_imports(path: Path, additions: tuple[str, ...]) -> None:
    source = read_source(path)
    updated = add_imports(source, path, additions)
    if updated == source:
        return
    with TemporaryDirectory(prefix=".fix-meta-imports-", dir=path.parent) as scratch:
        staged = Path(scratch) / path.name
        staged.write_bytes(updated.encode("utf-8"))
        staged.chmod(stat.S_IMODE(path.stat().st_mode))
        if read_source(path) != source:
            raise ValueError(f"{path} changed while adding imports; rerun the tool")
        staged.replace(path)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="+", type=int, metavar="N", help="case number to scan (repeatable)")
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1],
                        help="Lean 4.36.0 repository root (defaults to this script's repository)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="preview imports without writing")
    mode.add_argument("--check", action="store_true", help="exit 1 if any imports would be added")
    args = parser.parse_args()
    if any(case <= 0 for case in args.case):
        parser.error("case numbers must be positive")
    repo = args.repo.resolve()
    try:
        plan = list(needed_imports(repo, set(args.case)))
        for path, additions in plan:
            print(f"{path.relative_to(repo)}: {', '.join(additions)}")
            if not (args.dry_run or args.check):
                write_imports(path, additions)
    except (OSError, ValueError) as exc:
        raise SystemExit(f"fix_meta_imports: {exc}") from exc
    total = sum(len(additions) for _, additions in plan)
    action = "Would add" if args.dry_run or args.check else "Added"
    print(f"{action} {total} meta imports across {len(plan)} modules.")
    return int(args.check and bool(plan))


if __name__ == "__main__":
    raise SystemExit(main())
