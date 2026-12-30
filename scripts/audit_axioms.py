#!/usr/bin/env python3
"""Audit all registered Lean results with one private case closure per process."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]

from lean_status import verified_cases


def decode_module_name(components):
    return ".".join(part if part is not None else str(num) for part, num in components)


def audit_extra_case(case, command, checker, work, base_env, *, label="extra"):
    print(f"Auditing {label} private proof closure N{case}", flush=True)
    extra_snapshot = work / f"audit_extra_{case}.json"
    extra_snapshot.write_text(
        json.dumps(dict(cases=[], modules=[], declarations=0, nativeAxioms=[])),
        encoding="utf-8",
    )
    result = subprocess.run(
        [*command, str(checker.relative_to(ROOT))],
        cwd=ROOT,
        env=dict(
            base_env,
            DISK_COVERING_AUDIT_SNAPSHOT=str(extra_snapshot),
            DISK_COVERING_AUDIT_CASE=str(case),
        ),
    )
    if result.returncode:
        return result.returncode if result.returncode > 0 else 128 - result.returncode
    data = json.loads(extra_snapshot.read_text(encoding="utf-8"))
    modules = [decode_module_name(comps) for comps in data["modules"]]
    prefix = f"DiskCovering.N{case}."
    facade = f"DiskCovering.N{case}"
    case_modules = sum(1 for mod in modules if mod == facade or mod.startswith(prefix))
    shared_modules = len(modules) - case_modules
    declarations = int(data["declarations"])
    native_axioms = len(data["nativeAxioms"])
    print(
        f"{label.capitalize()} private audit passed for {facade}: {len(modules)} project modules "
        f"({case_modules} case modules, {shared_modules} shared modules), "
        f"{declarations} declarations, and {native_axioms} compiler-native decision axioms.",
        flush=True,
    )
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cases",
        type=int,
        nargs="+",
        default=[],
        metavar="N",
        help="privately audit only the selected case numbers (skips combined public DiskCovering audit)",
    )
    parser.add_argument(
        "--extra-cases",
        type=int,
        nargs="+",
        default=[],
        metavar="N",
        help="additional staged case numbers to privately audit outside DiskCovering.Results",
    )
    args = parser.parse_args(argv)
    if any(n <= 0 for n in (*args.cases, *args.extra_cases)):
        parser.error("case numbers must be positive")
    if args.cases and args.extra_cases:
        parser.error("--cases and --extra-cases are mutually exclusive")

    command = ["lake", "--wfail", "--no-cache"]
    overrides = ROOT / ".lake" / "package-overrides.json"
    if overrides.is_file():
        command.append("--packages=.lake/package-overrides.json")
    command += [
        "env", "lean", "-j1", "-DwarningAsError=true", "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
    ]
    with TemporaryDirectory(prefix="disk-covering-audit-") as directory:
        work = Path(directory)
        checker = ROOT / "scripts" / "audit_axioms.lean"
        if args.cases:
            base_env = dict(os.environ)
            base_env.pop("DISK_COVERING_AUDIT_CASE", None)
            failed = [case for case in dict.fromkeys(args.cases)
                      if audit_extra_case(case, command, checker, work, base_env, label="selected")]
            return report_failures(failed)

        cases = sorted(verified_cases(ROOT / "DiskCovering" / "Results.lean"))
        if not cases:
            raise ValueError("No registered cases in DiskCovering.Results")
        registered = set(cases)
        extra_cases = [n for n in dict.fromkeys(args.extra_cases) if n not in registered]

        snapshot = work / "audit.json"
        snapshot.write_text(json.dumps(dict(cases=[], modules=[], declarations=0, nativeAxioms=[])),
                            encoding="utf-8")
        env = dict(os.environ, DISK_COVERING_AUDIT_SNAPSHOT=str(snapshot))
        env.pop("DISK_COVERING_AUDIT_CASE", None)
        failed = []
        for case in cases:
            print(f"Auditing private proof closure N{case}", flush=True)
            result = subprocess.run(
                [*command, str(checker.relative_to(ROOT))], cwd=ROOT,
                env=dict(env, DISK_COVERING_AUDIT_CASE=str(case)),
            )
            if result.returncode:
                failed.append(case)
        if failed:  # the combined audit needs every private closure, so report them all and stop
            return report_failures(failed)
        print("Auditing the combined public interface", flush=True)
        # A static import initializes the public environment and its exported axiom summaries.
        source = checker.read_text(encoding="utf-8")
        lines = source.splitlines(keepends=True)
        if not lines or lines[0].strip() != "module":
            raise ValueError("audit_axioms.lean must start with `module`")
        idx = 1
        while idx < len(lines) and not lines[idx].strip():
            idx += 1
        header_lines = []
        while idx < len(lines) and lines[idx].lstrip().startswith(("import ", "meta import ", "public import ")):
            header_lines.append(lines[idx])
            idx += 1
        if not header_lines:
            raise ValueError("audit_axioms.lean is missing its import header")
        body = "".join(lines[idx:]).lstrip("\r\n")
        public_checker = work / "PublicAudit.lean"
        public_checker.write_text(
            "module\n\n" + "".join(header_lines) + "import DiskCovering\n\n" + body,
            encoding="utf-8",
        )
        result = subprocess.run([*command, "-R", str(work), str(public_checker)], cwd=ROOT, env=env)
        if result.returncode:
            return result.returncode if result.returncode > 0 else 128 - result.returncode
        failed = [extra for extra in extra_cases if audit_extra_case(extra, command, checker, work, env)]
        return report_failures(failed)


def report_failures(failed):
    """Every selected case is audited even after a failure; list the failures once at the end."""
    if failed:
        print("Axiom audit failed for " + ", ".join(f"N{n}" for n in failed), file=sys.stderr, flush=True)
        return 1
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        sys.exit(f"Axiom audit: {error}")
