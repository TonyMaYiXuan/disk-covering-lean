"""Read the cases exposed by the public Lean results module."""

from pathlib import Path
import re


CASE_IMPORT = re.compile(
    r"^[ \t]*public\s+import\s+DiskCovering\.N([1-9][0-9]*)[ \t]*$",
    re.MULTILINE,
)


def without_comments(source: str) -> str:
    """Treat Lean line comments and nested block comments as whitespace."""
    result = []
    index = 0
    depth = 0
    while index < len(source):
        marker = source[index:index + 2]
        if marker == "/-":
            if depth == 0:
                result.append(" ")
            depth += 1
            index += 2
        elif depth:
            if marker == "-/":
                depth -= 1
                index += 2
            else:
                if source[index] == "\n":
                    result.append("\n")
                index += 1
        elif marker == "--":
            newline = source.find("\n", index + 2)
            if newline == -1:
                break
            index = newline
        else:
            result.append(source[index])
            index += 1
    if depth:
        raise ValueError("Unclosed block comment in the Lean results module")
    return "".join(result)


def verified_cases(results: Path) -> frozenset[int]:
    """Return the cases publicly re-exported by DiskCovering.Results."""
    source = without_comments(results.read_text(encoding="utf-8"))
    return frozenset(int(number) for number in CASE_IMPORT.findall(source))


def case_status(n: int, verified: frozenset[int], facade_exists: bool) -> dict[str, str]:
    if n in verified:
        return {"status": "verified", "label": "Verified (Lean 4.36.0)"}
    return {"status": "pending_migration", "label": "Pending migration" if facade_exists else "Pending"}
