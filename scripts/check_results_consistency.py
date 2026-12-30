#!/usr/bin/env python3
"""Check the published Lean statements and exported JSON inputs. No Lean or TeX build."""

from decimal import Decimal
from fractions import Fraction
from itertools import combinations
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
RADII_SCHEMA = "disk-covering-atlas.radii.v1"
CONFIG_SCHEMA = "disk-covering-atlas.configuration.v1"
ORIENTATION_BASES = frozenset({
    "classical_horizontal_axis",
    "existing_standard",
    "proved_reflection_axis",
})

# Exact rational slack-disk coordinates bound to Lean declarations.
SLACK_CENTERS = {
    2: {1: (Fraction(1, 2), Fraction(0), None, None)},
    21: {14: (Fraction(43, 100), Fraction(0), "center_fourteen", "centers 14 = (43 / 100, 0)")},
    24: {2: (Fraction(9, 20), Fraction(0), "rattler_center", "centers 2 = (9/20, 0)")},
}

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


def _is_valid_index(value, n):
    return type(value) is int and 0 <= value < n


def _iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def _iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def _iv_mul(a, b):
    products = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(products), max(products))


def _iv_sq(a):
    if a[0] <= 0 <= a[1]:
        return (Fraction(0), max(a[0] * a[0], a[1] * a[1]))
    s0, s1 = a[0] * a[0], a[1] * a[1]
    return (min(s0, s1), max(s0, s1))


def _iv_norm2(vec):
    return _iv_add(_iv_sq(vec[0]), _iv_sq(vec[1]))


def _iv_det(u, v):
    return _iv_sub(_iv_mul(u[0], v[1]), _iv_mul(u[1], v[0]))


def validate_config(row, config):
    n = row["n"]
    require(config.get("schema") == CONFIG_SCHEMA,
            f"N{n}: configuration schema must be {CONFIG_SCHEMA!r}, got {config.get('schema')!r}")
    require(config.get("coordinate_system") == "standard",
            f"N{n}: coordinate_system must be 'standard', got {config.get('coordinate_system')!r}")
    require(config.get("orientation_basis") in ORIENTATION_BASES,
            f"N{n}: unrecognized orientation_basis {config.get('orientation_basis')!r}")
    require(config["n"] == n and config["construction_id"] == row["construction_id"],
            f"N{n}: radius and configuration identities differ")
    require(config.get("target") == {"center": ["0", "0"], "radius": "1"},
            f"N{n}: target disk must be centered at (0, 0) with exact radius 1")
    target_r = Fraction(config["target"]["radius"])
    require(target_r == 1, f"N{n}: target disk radius must equal 1")
    require(config["radius"] == {
        "interval": row["radius_interval"], "decimal": row["radius_decimal"],
    }, f"N{n}: configuration radius differs from radii.json")
    require(row.get("covering_density_certified_places") == PLACES,
            f"N{n}: covering_density_certified_places must be {PLACES}")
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

    # Contact edges: canonical strictly ascending unique pairs [i, j] with 0 <= i < j < n.
    edge_keys = set()
    prev_edge = None
    for edge in config["contact_edges"]:
        require(isinstance(edge, list) and len(edge) == 2 and
                all(_is_valid_index(i, n) for i in edge) and edge[0] < edge[1],
                f"N{n}: invalid or non-canonical contact edge {edge!r}")
        key = tuple(edge)
        require(key not in edge_keys, f"N{n}: duplicate contact edge {edge!r}")
        require(prev_edge is None or prev_edge < key, f"N{n}: contact_edges must be sorted canonically")
        prev_edge = key
        edge_keys.add(key)

    # Boundary contact pairs, interior contact triples, and higher-order contacts (orientation order preserved).
    bcp = config["boundary_contact_pairs"]
    ict = config["interior_contact_triples"]
    ihc = config["interior_higher_order_contacts"]
    bcp_sets = set()
    for pair in bcp:
        require(isinstance(pair, list) and len(pair) == 2 and
                all(_is_valid_index(i, n) for i in pair) and len(set(pair)) == 2,
                f"N{n}: invalid boundary_contact_pairs entry {pair!r}")
        key = tuple(sorted(pair))
        require(key not in bcp_sets, f"N{n}: duplicate boundary contact pair {pair!r}")
        bcp_sets.add(key)
    ict_sets = set()
    for triple in ict:
        require(isinstance(triple, list) and len(triple) == 3 and
                all(_is_valid_index(i, n) for i in triple) and len(set(triple)) == 3,
                f"N{n}: invalid interior_contact_triples entry {triple!r}")
        key = tuple(sorted(triple))
        require(key not in ict_sets, f"N{n}: duplicate interior contact triple {triple!r}")
        ict_sets.add(key)
    ihc_sets = set()
    for group in ihc:
        require(isinstance(group, list) and len(group) >= 4 and
                all(_is_valid_index(i, n) for i in group) and len(set(group)) == len(group),
                f"N{n}: invalid interior_higher_order_contacts entry {group!r}")
        key = tuple(sorted(group))
        require(key not in ihc_sets, f"N{n}: duplicate higher-order contact {group!r}")
        ihc_sets.add(key)

    # Cross-check contact_edges == union of pairs induced by boundary/triple/higher-order contacts.
    expected_edges = set(bcp_sets)
    for group in ict + ihc:
        for i, j in combinations(group, 2):
            expected_edges.add((min(i, j), max(i, j)))
    require(edge_keys == expected_edges,
            f"N{n}: contact_edges does not match union of boundary/interior contact groups")

    # Cross-check boundary_anchors center_indices against boundary_contact_pairs.
    anchor_sets = set()
    for idx, anchor in enumerate(config["boundary_anchors"]):
        ci = anchor["center_indices"]
        require(isinstance(ci, list) and len(ci) >= 1 and
                all(_is_valid_index(i, n) for i in ci) and len(set(ci)) == len(ci),
                f"N{n}: boundary anchor {idx} has invalid or duplicate center_indices {ci!r}")
        if n >= 2:
            key = tuple(sorted(ci))
            require(len(ci) == 2 and key not in anchor_sets,
                    f"N{n}: boundary anchor {idx} center_indices {ci!r} must be a unique pair")
            anchor_sets.add(key)
    if n >= 2:
        require(anchor_sets == bcp_sets,
                f"N{n}: boundary_anchors center_indices do not match boundary_contact_pairs")

    expected_contact = "exact" if row["analytic_expression"] is not None else "certified"
    require(config.get("contact_status") == expected_contact,
            f"N{n}: expected contact_status {expected_contact!r}, got {config.get('contact_status')!r}")
    slack = config["slack_disk_indices"]
    require(isinstance(slack, list) and all(_is_valid_index(i, n) for i in slack) and
            slack == sorted(set(slack)),
            f"N{n}: invalid or non-canonical slack disk indices {slack!r}")
    expected_slack = "has_slack_disks" if slack else "all_active"
    require(config.get("slack_status") == expected_slack,
            f"N{n}: expected slack_status {expected_slack!r}, got {config.get('slack_status')!r}")

    # Active-contact / slack-disk completeness and exact slack-disk coordinate checks.
    centers = [point_box(center) for center in config["centers"]]
    for idx, box in enumerate(centers):
        require(_iv_norm2(box)[1] < 1,
                f"N{n}: center {idx} must lie strictly inside the unit disk")
    active_disks = {i for edge in config["contact_edges"] for i in edge} | {
        i for anchor in config["boundary_anchors"] for i in anchor["center_indices"]
    }
    if n == 1:
        require(centers[0] == ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
                "N1: center 0 must be exact (0, 0)")
        require(len(config["boundary_anchors"]) == 4 and not config["contact_edges"] and
                not bcp and not ict and not ihc and not slack,
                "N1: unexpected contact or slack structure")
    elif n == 2:
        require(centers[0] == ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
                "N2: center 0 must be exact (0, 0)")
        require(not config["boundary_anchors"] and not config["contact_edges"] and
                not bcp and not ict and not ihc,
                "N2: unexpected contact or boundary anchor structure")
    else:
        require(len(config["boundary_anchors"]) >= 3 and len(bcp) >= 3 and len(config["contact_edges"]) >= 3,
                f"N{n}: covering at r < 1 must record at least 3 boundary anchors and contact edges")
        if n >= 4:
            require(len(ict) + len(ihc) >= 1,
                    f"N{n}: covering for n >= 4 must record interior contact triples or higher-order contacts")
        require(set(slack) == set(range(n)) - active_disks,
                f"N{n}: slack_disk_indices {slack!r} must equal non-active disks {sorted(set(range(n)) - active_disks)!r}")

    expected_slack_map = SLACK_CENTERS.get(n, {})
    require(slack == sorted(expected_slack_map),
            f"N{n}: slack_disk_indices {slack!r} does not match expected {sorted(expected_slack_map)!r}")
    for idx, (ex_x, ex_y, _, _) in expected_slack_map.items():
        require(centers[idx] == ((ex_x, ex_x), (ex_y, ex_y)),
                f"N{n}: slack disk {idx} center must equal exact ({ex_x}, {ex_y})")

    # Symmetry group and reflection axes consistency with radii.json.
    require(config.get("symmetry") == row.get("symmetry"),
            f"N{n}: configuration symmetry differs from radii.json")
    require(config["symmetry"].get("status") == "proved",
            f"N{n}: symmetry.status must be 'proved', got {config['symmetry'].get('status')!r}")
    group = config["symmetry"]["group"]
    axes = config["symmetry_axes"]
    seen_angles = set()
    for axis in axes:
        angle = parse_decimal(axis["angle_degrees"])
        require(Decimal(0) <= angle < Decimal(180),
                f"N{n}: symmetry axis angle {angle} outside [0, 180)")
        require(angle not in seen_angles, f"N{n}: duplicate symmetry axis angle {angle}")
        seen_angles.add(angle)
    if group in ("O(2)", "Cs"):
        require(len(axes) == 1, f"N{n}: symmetry group {group} expects 1 representative axis, got {len(axes)}")
    elif re.fullmatch(r"D([1-9][0-9]*)", group):
        expected_axes = int(group[1:])
        require(len(axes) == expected_axes,
                f"N{n}: symmetry group {group} expects {expected_axes} axes, got {len(axes)}")
    else:
        raise ValueError(f"N{n}: unrecognized symmetry group {group!r}")

    def _boxes_overlap(b1, b2):
        return (b1[0][0] <= b2[0][1] and b2[0][0] <= b1[0][1] and
                b1[1][0] <= b2[1][1] and b2[1][0] <= b1[1][1])

    if Decimal(0) in seen_angles:
        for idx, ((x_lo, x_hi), (y_lo, y_hi)) in enumerate(centers):
            ref = ((x_lo, x_hi), (-y_hi, -y_lo))
            require(any(_boxes_overlap(ref, other) for other in centers),
                    f"N{n}: center {idx} has no horizontal-axis reflection partner")
    if Decimal(90) in seen_angles:
        for idx, ((x_lo, x_hi), (y_lo, y_hi)) in enumerate(centers):
            ref = ((-x_hi, -x_lo), (y_lo, y_hi))
            require(any(_boxes_overlap(ref, other) for other in centers),
                    f"N{n}: center {idx} has no vertical-axis reflection partner")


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


def validate_triple_circumradii(config, radius_squared):
    """Exact rational interval check of 4 r^2 det(u, v)^2 = ||u||^2 ||v||^2 ||u - v||^2."""
    n = config["n"]
    centers = [point_box(center) for center in config["centers"]]
    all_triples = list(config["interior_contact_triples"])
    for group in config["interior_higher_order_contacts"]:
        all_triples.extend(combinations(group, 3))
    for triple in all_triples:
        i, j, k = triple
        u = (_iv_sub(centers[j][0], centers[i][0]), _iv_sub(centers[j][1], centers[i][1]))
        v = (_iv_sub(centers[k][0], centers[i][0]), _iv_sub(centers[k][1], centers[i][1]))
        w = (_iv_sub(centers[j][0], centers[k][0]), _iv_sub(centers[j][1], centers[k][1]))
        lhs = _iv_mul(_iv_mul((Fraction(4), Fraction(4)), radius_squared), _iv_sq(_iv_det(u, v)))
        rhs = _iv_mul(_iv_mul(_iv_norm2(u), _iv_norm2(v)), _iv_norm2(w))
        require(lhs[0] <= rhs[1] and rhs[0] <= lhs[1],
                f"N{n}: interior contact triple {list(triple)} violates circumradius condition")


def validate_boundary_anchors(config, radius_squared):
    n = config["n"]
    centers = [point_box(center) for center in config["centers"]]
    origin = ((0, 0), (0, 0))
    r_lo, r_hi = radius_squared
    for i, j in config["contact_edges"]:
        d2_lo, _ = squared_distance_bounds(centers[i], centers[j])
        require(d2_lo <= 4 * r_hi,
                f"N{n}: contact edge [{i}, {j}] exceeds maximum covering diameter 2r")
    if n >= 2 and not config["boundary_anchors"] and not config["slack_disk_indices"]:
        raise ValueError(f"N{n}: non-slack configuration must record boundary_anchors")
    for i, anchor in enumerate(config["boundary_anchors"]):
        box = point_box(anchor)
        lo, hi = squared_distance_bounds(box, origin)
        require(lo <= 1 <= hi, f"N{n}: boundary anchor {i} cannot lie on the unit circle")
        for center in anchor["center_indices"]:
            require(_is_valid_index(center, len(centers)),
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
    radii_doc = json.loads((DATA / "radii.json").read_text(encoding="utf-8"))
    require(radii_doc.get("schema") == RADII_SCHEMA,
            f"radii.json schema must be {RADII_SCHEMA!r}, got {radii_doc.get('schema')!r}")
    require(radii_doc.get("radius_variable") == "r",
            f"radii.json radius_variable must be 'r', got {radii_doc.get('radius_variable')!r}")
    require(radii_doc.get("radius_unit") == "target radius",
            f"radii.json radius_unit must be 'target radius', got {radii_doc.get('radius_unit')!r}")
    require(radii_doc.get("density_definition") == "n * r^2",
            f"radii.json density_definition must be 'n * r^2', got {radii_doc.get('density_definition')!r}")
    require(radii_doc.get("case_index_basis") == "zero-based center indices",
            f"radii.json case_index_basis must be 'zero-based center indices', got {radii_doc.get('case_index_basis')!r}")
    rows = radii_doc["cases"]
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
        validate_triple_circumradii(config, (r_lo, r_hi))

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
        if n == 2:
            require("if i = 0 then (0, 0) else (1 / 2, 0)" in " ".join(roots.split()),
                    "N2: Lean centers definition differs from published slack center (1/2, 0)")
        for idx, (_, _, thm_name, expected_sig) in SLACK_CENTERS.get(n, {}).items():
            if thm_name is not None:
                require(declaration(roots, thm_name) == expected_sig,
                        f"N{n}: Lean slack-center theorem {thm_name} differs from expected {expected_sig!r}")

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
