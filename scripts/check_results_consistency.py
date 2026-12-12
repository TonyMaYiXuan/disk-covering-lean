#!/usr/bin/env python3
"""Check the published Lean statements and exported JSON inputs. No Lean or TeX build."""

from decimal import Decimal
from fractions import Fraction
import json
from math import ceil, floor
from pathlib import Path
import re
import sys

from check_public_style import imports, inspect, mask_trivia
from lean_status import CASE_IMPORT, case_status


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"

NUMBER = r"[0-9]+(?:\.[0-9]+)?"
DECIMAL_PATTERN = re.compile(r"-?\d+(?:\.\d+)?\Z")
PLACES = 20
SCALE = 10**PLACES

# Published spellings of the elementary expressions in the two JSON fields.
FORMULAS = {
    "1": ("1", "1"),
    "sqrt(3)/2": ("Real.sqrt 3 / 2", r"\sqrt{3}/2"),
    "1/sqrt(2)": ("1 / Real.sqrt 2", r"1/\sqrt{2}"),
    "1/2": ("1 / 2", "1/2"),
    "1/(1 + 2 cos(2 pi/7))": ("1 / (1 + 2 * Real.cos (2 * Real.pi / 7))", r"1/(1 + 2\cos(2\pi/7))"),
    "sqrt(2) - 1": ("Real.sqrt 2 - 1", r"\sqrt{2} - 1"),
    "1/(1 + 2 cos(2 pi/9))": ("1 / (1 + 2 * Real.cos (2 * Real.pi / 9))", r"1/(1 + 2\cos(2\pi/9))"),
    "1/sqrt(13)": ("1 / Real.sqrt 13", r"1/\sqrt{13}"),
    "1/sqrt(32 cos(pi/7)^4 - 8 cos(pi/7)^2 + 1)": (
        "1 / Real.sqrt (32 * Real.cos (Real.pi / 7) ^ 4 - 8 * Real.cos (Real.pi / 7) ^ 2 + 1)",
        r"1/\sqrt{32\cos^4(\pi/7) - 8\cos^2(\pi/7) + 1}",
    ),
    "1/sqrt(9 + 6 sqrt(2))": ("1 / Real.sqrt (9 + 6 * Real.sqrt 2)", r"1/\sqrt{9 + 6\sqrt{2}}"),
    None: (None, None),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def parse_decimal(value):
    require(isinstance(value, str) and DECIMAL_PATTERN.fullmatch(value),
            f"expected a finite decimal string, got {value!r}")
    return Decimal(value)


def source(module):
    return ROOT.joinpath(*module.split(".")).with_suffix(".lean")


def declaration(code, name):
    signatures = re.findall(rf"\btheorem {name}\s*:\s*(.*?)\s*:=", code, re.DOTALL)
    require(len(signatures) == 1, f"expected one theorem {name}, found {len(signatures)}")
    return " ".join(signatures[0].split())


def public_root_sources(facade, pending):
    sources = []
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        path = source(module)
        if module.endswith(".Configuration") or module.startswith(facade + ".Root."):
            sources.append(mask_trivia(path.read_text(encoding="utf-8")))
        _, header, _ = inspect(path, False, False)
        pending.extend(name for _, modifiers, all_import, name in header
                       if modifiers == ["public"] and not all_import and name.startswith(facade + "."))
    return "\n".join(sources)


def fixed(digits):
    return f"{digits // SCALE}.{digits % SCALE:0{PLACES}d}"


def validate_config(row, config):
    n = row["n"]
    require(config["n"] == n and config["construction_id"] == row["construction_id"],
            f"N{n}: radius and configuration identities differ")
    require(config["radius"] == {
        "interval": row["radius_interval"], "decimal": row["radius_decimal"],
    }, f"N{n}: configuration radius differs from radii.json")
    for key in ("radius_decimal", "covering_density"):
        value = row[key]
        parse_decimal(value)
        require(re.fullmatch(r"\d+\.\d{20}", value), f"N{n}: {key} must have exactly 20 decimal places")
    indices = [center["index"] for center in config["centers"]]
    require(indices == list(range(n)), f"N{n}: expected centers in index order 0 through {n - 1}")
    for point in config["centers"] + config["boundary_anchors"]:
        for axis in ("x", "y"):
            coord = point[axis]
            c_lo = parse_decimal(coord["interval"]["lower"])
            c_hi = parse_decimal(coord["interval"]["upper"])
            c_dec = parse_decimal(coord["decimal"])
            require(c_lo <= c_dec <= c_hi, f"N{n}: coordinate decimal outside interval")
            require(coord["decimal_certified_places"] == PLACES,
                    f"N{n}: coordinate decimal_certified_places must be {PLACES}")
            require(re.fullmatch(r"-?\d+\.\d{20}", coord["decimal"]) and
                    not coord["decimal"].startswith("-0.00000000000000000000"),
                    f"N{n}: coordinate decimal must have normalized 20 decimal places")
            if c_lo == c_hi:
                require(c_lo == c_dec and
                        re.fullmatch(r"-?\d+(?:\.\d{1,20})?", coord["interval"]["lower"]),
                        f"N{n}: exact coordinate interval mismatch")
            else:
                for end_s in (coord["interval"]["lower"], coord["interval"]["upper"]):
                    require(re.fullmatch(r"-?\d+\.\d{20}", end_s) and
                            not end_s.startswith("-0.00000000000000000000"),
                            f"N{n}: non-exact coordinate interval must use 20 decimal places")
                width = c_hi - c_lo
                require(width in (Decimal("1e-20"), Decimal("2e-20")),
                        f"N{n}: coordinate interval width must be 1e-20 or 2e-20, got {width}")
                if width == Decimal("1e-20"):
                    require(coord["decimal"] in (coord["interval"]["lower"], coord["interval"]["upper"]),
                            f"N{n}: 1-ULP coordinate decimal must match an endpoint")
                else:
                    require(c_dec * 2 == c_lo + c_hi,
                            f"N{n}: 2-ULP straddling coordinate decimal must be interval midpoint")
    for edge in config["contact_edges"]:
        require(len(edge) == 2 and edge[0] != edge[1] and all(i in indices for i in edge),
                f"N{n}: invalid contact edge {edge!r}")
    expected_contact = "exact" if row["analytic_expression"] is not None else "certified"
    require(config.get("contact_status") == expected_contact,
            f"N{n}: expected contact_status {expected_contact!r}, got {config.get('contact_status')!r}")
    slack = config["slack_disk_indices"]
    require(len(set(slack)) == len(slack) and all(i in indices for i in slack),
            f"N{n}: invalid slack disk indices")
    expected_slack = "has_slack_disks" if slack else "all_active"
    require(config.get("slack_status") == expected_slack,
            f"N{n}: expected slack_status {expected_slack!r}, got {config.get('slack_status')!r}")
    for axis in config["symmetry_axes"]:
        parse_decimal(axis["angle_degrees"])


def point_box(point):
    return tuple(
        tuple(Fraction(point[axis]["interval"][end]) for end in ("lower", "upper"))
        for axis in ("x", "y")
    )


def squared_distance_bounds(first, second):
    lower = upper = 0
    for (a_lo, a_hi), (b_lo, b_hi) in zip(first, second):
        lo, hi = a_lo - b_hi, a_hi - b_lo
        upper += max(lo**2, hi**2)
        if not lo <= 0 <= hi:
            lower += min(lo**2, hi**2)
    return lower, upper


def validate_boundary_anchors(config, radius_squared):
    n = config["n"]
    centers = [point_box(center) for center in config["centers"]]
    origin = ((0, 0), (0, 0))
    r_lo, r_hi = radius_squared
    for i, anchor in enumerate(config["boundary_anchors"]):
        box = point_box(anchor)
        lo, hi = squared_distance_bounds(box, origin)
        require(lo <= 1 <= hi, f"N{n}: boundary anchor {i} cannot lie on the unit circle")
        for center in anchor["center_indices"]:
            require(type(center) is int and 0 <= center < len(centers),
                    f"N{n}: boundary anchor {i} has invalid center index {center!r}")
            lo, hi = squared_distance_bounds(box, centers[center])
            require(lo <= r_hi and r_lo <= hi,
                    f"N{n}: boundary anchor {i} cannot lie on disk {center}'s boundary")


def check_facade(facade, row, bounds, status):
    source_text = source(facade).read_text(encoding="utf-8")
    code = mask_trivia(source_text)
    header, end = imports(code)
    require(bool(header) and not code[end:].strip() and all(
        modifiers == ["public"] and not all_import and name.startswith(facade + ".")
        for _, modifiers, all_import, name in header),
        f"{facade}: expected public case imports and documentation")
    doc = [
        f"Public Lean status: {status}.",
        f"Radius (20 decimal places): `{row['radius_decimal']}`.",
        f"Exact closed radius interval: `[{bounds[0]}, {bounds[1]}]`.",
    ]
    formula = row["analytic_expression"]
    if formula is not None:
        doc.append(f"Analytic radius: `{formula}`.")
    require("\n".join(doc) + "\n\n" in source_text and
            source_text.count("Analytic radius:") == int(formula is not None),
            f"{facade}: facade radius or status differs")
    return [name for _, _, _, name in header]


def check():
    results = mask_trivia(source("DiskCovering.Results").read_text(encoding="utf-8"))
    registered = tuple(int(n) for n in CASE_IMPORT.findall(results))
    require(bool(registered) and list(registered) == sorted(set(registered)),
            "Results must register a strictly increasing nonempty list of cases")
    rows = json.loads((DATA / "radii.json").read_text(encoding="utf-8"))["cases"]
    ns = [row["n"] for row in rows]
    require(
        bool(rows)
        and all(isinstance(n, int) and not isinstance(n, bool) and n > 0 for n in ns)
        and ns == sorted(set(ns)),
        "radii.json must list a strictly increasing nonempty sequence of positive case numbers",
    )
    require(set(registered).issubset(ns), "Results registers a case missing from radii.json")
    config_files = {p.name for p in (DATA / "configurations").glob("n*.json")}
    require(config_files == {f"n{n:02}.json" for n in ns},
            "data/configurations/nXX.json files must match radii.json 1-to-1")
    analytic = frozenset(row["n"] for row in rows if row["analytic_expression"] is not None)
    analytic_reg = sum(1 for n in registered if n in analytic)
    expected_theorems = 3 * len(registered) + analytic_reg
    require(len(re.findall(r"^public theorem\b", results, re.MULTILINE)) == expected_theorems,
            f"Results must export {expected_theorems} presentation theorems (3 per case + 1 value per analytic case)")

    staged_extra = 0
    for row in rows:
        n = row["n"]
        facade = f"DiskCovering.N{n}"
        facade_exists = source(facade).is_file()
        status = case_status(n, frozenset(registered), facade_exists)
        require(row["lean_status"] == status, f"N{n}: JSON registration status differs")
        config = json.loads((DATA / "configurations" / f"n{n:02}.json").read_text(encoding="utf-8"))
        validate_config(row, config)

        bounds = tuple(row["radius_interval"][key] for key in ("lower", "upper"))
        radius_lo, radius_hi = map(Fraction, bounds)
        lo, hi = radius_lo * SCALE, radius_hi * SCALE
        require("certified_root_box" not in row, f"N{n}: legacy certified_root_box must be omitted")
        if lo == hi:
            require(lo.denominator == 1 and row["radius_decimal"] == fixed(int(lo)) and
                    row["radius_decimal_certified_places"] == PLACES,
                    f"N{n}: exact rational radius interval mismatch")
        else:
            require(re.fullmatch(r"\d+\.\d{20}", bounds[0]) and re.fullmatch(r"\d+\.\d{20}", bounds[1]),
                    f"N{n}: published radius_interval must use 20 decimal places")
            require(lo.denominator == 1 and hi.denominator == 1 and int(lo) + 1 == int(hi),
                    f"N{n}: published radius_interval must be a 20-place 1-ULP enclosure")
            require(row["radius_decimal"] in bounds and row["radius_decimal_certified_places"] == PLACES,
                    f"N{n}: published rounded decimal must match one 20-place endpoint")

        r_lo, r_hi = radius_lo**2, radius_hi**2
        density = Fraction(row["covering_density"]) * SCALE
        # Round the bounds outwards to the published precision.
        require(floor(n * r_lo * SCALE) <= density <= ceil(n * r_hi * SCALE),
                f"N{n}: covering density is inconsistent with n * r^2")
        validate_boundary_anchors(config, (r_lo, r_hi))

        formula = row["analytic_expression"]
        require(formula in FORMULAS, f"N{n}: unknown analytic_expression {formula!r}")
        lean, latex = FORMULAS[formula]
        require(row["analytic_latex"] == latex, f"N{n}: analytic LaTeX differs")

        if facade_exists and n not in registered:
            staged_extra += 1
            providers = check_facade(facade, row, bounds, "Pending migration")
            if f"{facade}.Root.RadiusBounds" in providers:
                roots = public_root_sources(facade, providers)
                full = re.fullmatch(rf"({NUMBER}) ≤ radius ∧ radius ≤ ({NUMBER})", declaration(roots, "radius_bounds"))
                require(full and full.groups() == bounds, f"N{n}: staged Lean radius_bounds differs from radii.json")
            continue

        if n not in registered:
            continue

        providers = check_facade(facade, row, bounds, "Registered optimality")
        require(f"{facade}.Root.RadiusBounds" in providers, f"N{n}: facade must publicly import Root.RadiusBounds")
        require(row["optimality_status"] == "proved" and row["lean_theorem"] == f"{facade}.optimalRadius_{n}",
                f"N{n}: public theorem or mathematical status differs")
        roots = public_root_sources(facade, providers)
        full = re.fullmatch(rf"({NUMBER}) ≤ radius ∧ radius ≤ ({NUMBER})", declaration(roots, "radius_bounds"))
        require(full and full.groups() == bounds, f"N{n}: Lean radius_bounds differs from radii.json")

        checks = []
        if lean is not None:
            require(declaration(roots, "radius_eq") == f"radius = {lean}",
                    f"N{n}: case radius_eq differs")
            checks.append((f"optimalRadius_{n}_value", f"optimalRadius {n} = {lean}"))
        checks.extend((
            (f"optimalRadius_{n}_bounds",
             f"{bounds[0]} ≤ optimalRadius {n} ∧ optimalRadius {n} ≤ {bounds[1]}"),
            (f"optimalRadius_{n}_attained", f"optimalRadius {n} = N{n}.radius"),
            (f"covers_{n}_optimal", f"covers {n} N{n}.centers N{n}.radius"),
        ))
        for name, expected in checks:
            require(declaration(results, name) == expected, f"N{n}: Results theorem {name} differs")

    return len(registered), expected_theorems, analytic_reg, staged_extra, len(rows)


if __name__ == "__main__":
    try:
        reg_n, thm_n, ana_n, staged_n, cfg_n = check()
    except (OSError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"Results consistency: {error}")
    print(
        f"Results consistency: {reg_n} registered cases (+{staged_n} staged), "
        f"{thm_n} public theorems ({reg_n} bounds + {ana_n} formulas + {reg_n} attained + {reg_n} covers), "
        f"{cfg_n} configuration entries"
    )
