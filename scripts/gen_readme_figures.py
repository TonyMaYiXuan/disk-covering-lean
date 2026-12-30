#!/usr/bin/env python3
"""Generate reproducible light/dark SVG figures for README.md from live repo data.

All outputs are deterministic, LF-terminated, pure-stdlib SVGs:
  - docs/figures/configurations-gallery-{light,dark}.svg
      5-column optimal covering gallery from data/radii.json and data/configurations/.
  - docs/figures/source-footprint-{light,dark}.svg
      Proportional concentric-disk source footprint from scripts/repo_stats.py.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, ROUND_HALF_UP
import json
import math
from pathlib import Path
import sys
from xml.sax.saxutils import escape

from lean_status import verified_cases
import repo_stats


ROOT = Path(__file__).resolve().parents[1]
DATA_DIR = ROOT / "data"
DEFAULT_OUT_DIR = ROOT / "docs" / "figures"
RESULTS_LEAN = ROOT / "DiskCovering" / "Results.lean"

FONT_FAMILY = "-apple-system, BlinkMacSystemFont, 'Segoe UI', Helvetica, Arial, sans-serif"
SIX_PLACES = Decimal("0.000001")
GALLERY_LIMIT = 1.54

THEMES = {
    "light": {
        "bg": "#FFFFFF",
        "border": "#D8E0E4",
        "ink": "#18242C",
        "muted": "#55666F",
        "subtle": "#6E7F88",
        "hairline": "#D7E0E4",
        "target_fill": "#F2F7F7",
        "rim": "#18242C",
        "disk_fill": "#58B9C5",
        "disk_fill_opacity": "0.26",
        "disk_stroke": "#166D74",
        "disk_stroke_opacity": "0.80",
        "center_dot": "#13565C",
        "axis": "#446B9C",
        "axis_opacity": "0.85",
        "slack_fill": "#EAB56B",
        "slack_fill_opacity": "0.48",
        "slack_stroke": "#A34F17",
        "slack_dot": "#8C4110",
        "proof_fill": "#166D74",
        "proof_stroke": "#0F4F54",
        "data_fill": "#58B9C5",
        "data_fill_opacity": "0.29",
        "data_stroke": "#166D74",
        "data_stroke_opacity": "0.72",
        "ref_stroke": "#8A9AA3",
    },
    "dark": {
        "bg": "#0D1117",
        "border": "#26323B",
        "ink": "#E6EDF3",
        "muted": "#A0B1BD",
        "subtle": "#7E909C",
        "hairline": "#25313A",
        "target_fill": "#122128",
        "rim": "#DCE7EE",
        "disk_fill": "#58B9C5",
        "disk_fill_opacity": "0.22",
        "disk_stroke": "#6ECBD6",
        "disk_stroke_opacity": "0.82",
        "center_dot": "#B2ECF4",
        "axis": "#7AA8E0",
        "axis_opacity": "0.85",
        "slack_fill": "#EAB56B",
        "slack_fill_opacity": "0.38",
        "slack_stroke": "#F2BD70",
        "slack_dot": "#FFD79E",
        "proof_fill": "#57BCC9",
        "proof_stroke": "#9BE1EA",
        "data_fill": "#26727C",
        "data_fill_opacity": "0.36",
        "data_stroke": "#57BCC9",
        "data_stroke_opacity": "0.74",
        "ref_stroke": "#5E7280",
    },
}


def fnum(value: float, digits: int = 2) -> str:
    if not math.isfinite(value):
        raise ValueError(f"Non-finite SVG coordinate: {value!r}")
    text = f"{value:.{digits}f}"
    if "." in text:
        text = text.rstrip("0").rstrip(".")
    return "0" if text in ("", "-0") else text


def fmt_mb(nbytes: int) -> str:
    mb = nbytes / 1e6
    if mb >= 100.0:
        return f"{mb:.0f} MB"
    if mb >= 1.0:
        return f"{mb:.1f} MB"
    if nbytes >= 1_000:
        return f"{nbytes / 1e3:.0f} KB"
    return f"{nbytes} B"


def fmt_mb_compact(nbytes: int) -> str:
    mb = nbytes / 1e6
    if mb >= 100.0:
        return f"{mb:.0f} MB"
    if mb >= 1.0:
        return f"{mb:.1f} MB"
    if mb >= 0.1:
        return f"{mb:.2f} MB"
    if nbytes >= 1_000:
        return f"{nbytes / 1e3:.0f} KB"
    return f"{nbytes} B"


def round_six(decimal_str: str) -> str:
    return str(Decimal(decimal_str).quantize(SIX_PLACES, rounding=ROUND_HALF_UP))


def format_range(ns: list[int]) -> str:
    parts: list[str] = []
    i = 0
    while i < len(ns):
        j = i
        while j + 1 < len(ns) and ns[j + 1] == ns[j] + 1:
            j += 1
        if j - i >= 2:
            parts.append(f"{ns[i]}\u2013{ns[j]}")
        else:
            parts.extend(str(k) for k in ns[i : j + 1])
        i = j + 1
    return ", ".join(parts)


def svg_header(width: int, height: int, title_id: str, title: str, desc: str, theme: dict[str, str]) -> list[str]:
    return [
        '<?xml version="1.0" encoding="UTF-8"?>',
        (
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" '
            f'width="{width}" height="{height}" role="img" '
            f'aria-labelledby="{title_id}-title {title_id}-desc">'
        ),
        f'  <title id="{title_id}-title">{escape(title)}</title>',
        f'  <desc id="{title_id}-desc">{escape(desc)}</desc>',
        "  <style>",
        f"    text {{ font-family: {FONT_FAMILY}; }}",
        "  </style>",
        (
            f'  <rect x="0.5" y="0.5" width="{width - 1}" height="{height - 1}" rx="10" '
            f'fill="{theme["bg"]}" stroke="{theme["border"]}" stroke-width="1"/>'
        ),
    ]


def load_verified_data() -> tuple[list[int], dict[int, dict], dict[int, dict]]:
    verified = sorted(verified_cases(RESULTS_LEAN))
    if not verified:
        raise ValueError("No verified cases found in DiskCovering/Results.lean")
    radii_doc = json.loads((DATA_DIR / "radii.json").read_text(encoding="utf-8"))
    by_n = {int(row["n"]): row for row in radii_doc["cases"]}
    configs: dict[int, dict] = {}
    for n in verified:
        if n not in by_n:
            raise ValueError(f"Case n={n} missing from data/radii.json")
        cfg_path = DATA_DIR / "configurations" / f"n{n:02}.json"
        configs[n] = json.loads(cfg_path.read_text(encoding="utf-8"))
    return verified, by_n, configs


def render_gallery(
    verified: list[int],
    radii: dict[int, dict],
    configs: dict[int, dict],
    theme_name: str,
) -> str:
    t = THEMES[theme_name]
    cols = 5
    rows = math.ceil(len(verified) / cols)
    margin_x = 34
    cell_w = 178
    width = margin_x * 2 + cols * cell_w
    header_h = 68
    diagram_px = 128.0
    row_h = 158
    footer_h = 56
    height = header_h + rows * row_h + footer_h
    scale = diagram_px / (2.0 * GALLERY_LIMIT)

    slack_cases = [n for n in verified if configs[n].get("slack_disk_indices")]
    range_label = format_range(verified)
    slack_label = format_range(slack_cases)

    lines = svg_header(
        width,
        height,
        f"gallery-{theme_name}",
        f"Optimal unit-disk coverings for n = {range_label}",
        (
            f"A {cols}-column gallery of representative optimal coverings of the closed unit disk "
            f"by n congruent closed disks for n = {range_label}, rendered from data/radii.json and "
            "data/configurations/."
        ),
        t,
    )

    lines.append(
        f'  <text x="{margin_x}" y="35" font-size="18" font-weight="600" '
        f'fill="{t["ink"]}">Optimal unit-disk coverings (n = {escape(range_label)})</text>'
    )
    lines.append(
        f'  <text x="{margin_x}" y="55" font-size="11.5" fill="{t["muted"]}">'
        "Representative covers in standard orientation at uniform scale; radii rounded to 6 decimal places "
        "from certified 20-decimal exports."
        "</text>"
    )
    lines.append(
        f'  <line x1="{margin_x}" y1="{header_h}" x2="{width - margin_x}" y2="{header_h}" '
        f'stroke="{t["hairline"]}" stroke-width="1"/>'
    )

    for idx, n in enumerate(verified):
        row = idx // cols
        col = idx % cols
        cx = margin_x + col * cell_w + cell_w * 0.5
        cy = header_h + row * row_h + 14.0 + diagram_px * 0.5
        cfg = configs[n]
        row_data = radii[n]
        r_lo = float(row_data["radius_interval"]["lower"])
        r_hi = float(row_data["radius_interval"]["upper"])
        r = 0.5 * (r_lo + r_hi)
        r_px = r * scale
        slack = set(cfg.get("slack_disk_indices") or [])

        # Target unit disk fill
        lines.append(
            f'  <g id="n{n:02}">'
        )
        lines.append(
            f'    <circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(scale)}" '
            f'fill="{t["target_fill"]}"/>'
        )

        # Covering disks (active first, then slack/redundant on top for clarity)
        centers = cfg["centers"]
        active_centers = [pt for pt in centers if pt["index"] not in slack]
        slack_centers = [pt for pt in centers if pt["index"] in slack]

        for pt in active_centers:
            px = cx + float(pt["x"]["decimal"]) * scale
            py = cy - float(pt["y"]["decimal"]) * scale
            if abs(float(pt["x"]["decimal"])) + r > GALLERY_LIMIT + 1e-6 or abs(float(pt["y"]["decimal"])) + r > GALLERY_LIMIT + 1e-6:
                raise ValueError(f"n={n}: disk {pt['index']} exceeds GALLERY_LIMIT={GALLERY_LIMIT}")
            lines.append(
                f'    <circle cx="{fnum(px)}" cy="{fnum(py)}" r="{fnum(r_px)}" '
                f'fill="{t["disk_fill"]}" fill-opacity="{t["disk_fill_opacity"]}" '
                f'stroke="{t["disk_stroke"]}" stroke-opacity="{t["disk_stroke_opacity"]}" '
                f'stroke-width="0.85"/>'
            )

        for pt in slack_centers:
            px = cx + float(pt["x"]["decimal"]) * scale
            py = cy - float(pt["y"]["decimal"]) * scale
            if abs(float(pt["x"]["decimal"])) + r > GALLERY_LIMIT + 1e-6 or abs(float(pt["y"]["decimal"])) + r > GALLERY_LIMIT + 1e-6:
                raise ValueError(f"n={n}: slack disk {pt['index']} exceeds GALLERY_LIMIT={GALLERY_LIMIT}")
            lines.append(
                f'    <circle cx="{fnum(px)}" cy="{fnum(py)}" r="{fnum(r_px)}" '
                f'fill="{t["slack_fill"]}" fill-opacity="{t["slack_fill_opacity"]}" '
                f'stroke="{t["slack_stroke"]}" stroke-width="1.25"/>'
            )

        # Reflection axes
        for ax in cfg.get("symmetry_axes") or []:
            ang = math.radians(float(ax["angle_degrees"]))
            dx = math.cos(ang) * scale
            dy = math.sin(ang) * scale
            lines.append(
                f'    <line x1="{fnum(cx - dx)}" y1="{fnum(cy + dy)}" '
                f'x2="{fnum(cx + dx)}" y2="{fnum(cy - dy)}" '
                f'stroke="{t["axis"]}" stroke-opacity="{t["axis_opacity"]}" '
                f'stroke-width="0.95" stroke-dasharray="3.2 2.4" stroke-linecap="round"/>'
            )

        # Unit circle rim
        lines.append(
            f'    <circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(scale)}" '
            f'fill="none" stroke="{t["rim"]}" stroke-width="1.45"/>'
        )

        # Center dots
        dot_r = 0.032 * scale
        for pt in active_centers:
            px = cx + float(pt["x"]["decimal"]) * scale
            py = cy - float(pt["y"]["decimal"]) * scale
            lines.append(
                f'    <circle cx="{fnum(px)}" cy="{fnum(py)}" r="{fnum(dot_r)}" '
                f'fill="{t["center_dot"]}"/>'
            )
        for pt in slack_centers:
            px = cx + float(pt["x"]["decimal"]) * scale
            py = cy - float(pt["y"]["decimal"]) * scale
            lines.append(
                f'    <circle cx="{fnum(px)}" cy="{fnum(py)}" r="{fnum(dot_r)}" '
                f'fill="{t["slack_dot"]}"/>'
            )

        # Labels
        label_y = header_h + row * row_h + 14.0 + diagram_px + 2.0
        r_text = round_six(row_data["radius_decimal"])
        lines.append(
            f'    <text x="{fnum(cx)}" y="{fnum(label_y)}" text-anchor="middle" '
            f'font-size="12.5" font-weight="600" fill="{t["ink"]}">{n}</text>'
        )
        lines.append(
            f'    <text x="{fnum(cx)}" y="{fnum(label_y + 14.5)}" text-anchor="middle" '
            f'font-size="10.2" fill="{t["muted"]}">{escape(r_text)}</text>'
        )
        lines.append("  </g>")

    # Bottom legend
    foot_top = header_h + rows * row_h + 8
    lines.append(
        f'  <line x1="{margin_x}" y1="{foot_top}" x2="{width - margin_x}" y2="{foot_top}" '
        f'stroke="{t["hairline"]}" stroke-width="1"/>'
    )
    ly = foot_top + 27
    legend_items = [
        ("line_rim", "unit circle", 104),
        ("disk", "covering disk", 122),
        ("axis", "reflection axis", 124),
        ("slack", f"slack / redundant disk (n = {slack_label})", 230),
    ]
    total_w = sum(w for _, _, w in legend_items)
    lx = (width - total_w) * 0.5
    for kind, label, item_w in legend_items:
        if kind == "line_rim":
            lines.append(
                f'  <line x1="{fnum(lx)}" y1="{ly - 3.5}" x2="{fnum(lx + 18)}" y2="{ly - 3.5}" '
                f'stroke="{t["rim"]}" stroke-width="1.6" stroke-linecap="round"/>'
            )
            tx = lx + 25
        elif kind == "disk":
            lines.append(
                f'  <circle cx="{fnum(lx + 7)}" cy="{ly - 3.5}" r="5.5" '
                f'fill="{t["disk_fill"]}" fill-opacity="{t["disk_fill_opacity"]}" '
                f'stroke="{t["disk_stroke"]}" stroke-opacity="{t["disk_stroke_opacity"]}" stroke-width="1"/>'
            )
            tx = lx + 19
        elif kind == "axis":
            lines.append(
                f'  <line x1="{fnum(lx)}" y1="{ly - 3.5}" x2="{fnum(lx + 18)}" y2="{ly - 3.5}" '
                f'stroke="{t["axis"]}" stroke-opacity="{t["axis_opacity"]}" '
                f'stroke-width="1.2" stroke-dasharray="3.2 2.4" stroke-linecap="round"/>'
            )
            tx = lx + 25
        else:
            lines.append(
                f'  <circle cx="{fnum(lx + 7)}" cy="{ly - 3.5}" r="5.5" '
                f'fill="{t["slack_fill"]}" fill-opacity="{t["slack_fill_opacity"]}" '
                f'stroke="{t["slack_stroke"]}" stroke-width="1.25"/>'
            )
            tx = lx + 19
        lines.append(
            f'  <text x="{fnum(tx)}" y="{ly}" font-size="10.8" fill="{t["muted"]}">{escape(label)}</text>'
        )
        lx += item_w

    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def render_footprint(
    verified: list[int],
    groups: dict[str, dict],
    theme_name: str,
) -> str:
    t = THEMES[theme_name]
    cols = 6
    rows_n = math.ceil(len(verified) / cols)
    margin_x = 34
    cell_w = 148
    width = margin_x * 2 + cols * cell_w
    header_h = 104
    footer_h = 46

    case_stats = [groups[f"N{n}"] for n in verified]
    max_bytes = max(g["bytes"] for g in case_stats)
    max_r = 58.0

    def area_r(nbytes: float) -> float:
        if nbytes <= 0:
            return 0.0
        return max_r * math.sqrt(nbytes / max_bytes)

    # Compute compact variable row heights so small early cases stay balanced.
    row_layouts: list[tuple[float, float, float]] = []
    y_cursor = header_h + 12.0
    for r_idx in range(rows_n):
        row_ns = verified[r_idx * cols : (r_idx + 1) * cols]
        row_max_r = max(max(area_r(groups[f"N{n}"]["bytes"]), 2.2) for n in row_ns)
        pad_top = 12.0 if row_max_r >= 20 else 16.0
        cy = y_cursor + pad_top + row_max_r
        label_y = cy + row_max_r + 17.5
        row_bottom = label_y + 24.0
        row_layouts.append((cy, label_y, row_bottom))
        y_cursor = row_bottom + 8.0

    height = int(math.ceil(y_cursor + footer_h))

    shared_bytes = groups["Shared"]["bytes"] + groups["Top"]["bytes"]
    total_files = sum(g["files"] for g in groups.values())
    total_bytes = sum(g["bytes"] for g in groups.values())
    proof_bytes = sum(g["proof_bytes"] for g in groups.values())
    data_bytes = sum(g["data_bytes"] for g in groups.values())
    range_label = format_range(verified)

    lines = svg_header(
        width,
        height,
        f"footprint-{theme_name}",
        f"Lean source footprint by case for N{verified[0]}-N{verified[-1]}",
        (
            f"Proportional concentric-disk chart of Lean source bytes across DiskCovering/N{verified[0]} "
            f"through N{verified[-1]}. Inner solid disks show proof and checker code; outer rings show "
            "certificate data and numbered shards."
        ),
        t,
    )

    # Header left: title, subtitle, inline swatches
    lines.append(
        f'  <text x="{margin_x}" y="34" font-size="18" font-weight="600" '
        f'fill="{t["ink"]}">Lean source footprint by case</text>'
    )
    lines.append(
        f'  <text x="{margin_x}" y="53" font-size="11.2" fill="{t["muted"]}">'
        f'Area proportional to .lean source bytes across N{verified[0]}&#8211;N{verified[-1]} '
        f'(incl. N&lt;n&gt;.lean) &#183; {total_files:,} modules, {fmt_mb(total_bytes)} total '
        f'({fmt_mb(shared_bytes)} shared &amp; top-level)'
        "</text>"
    )
    lines.append(
        f'  <text x="{margin_x}" y="70" font-size="10.8" fill="{t["subtle"]}">'
        f'Library totals: {fmt_mb(proof_bytes)} proof &amp; checker code &#183; '
        f'{fmt_mb(data_bytes)} certificate data &amp; shards'
        "</text>"
    )

    # Inline color legend
    leg_y = 90
    lines.append(
        f'  <circle cx="{margin_x + 6}" cy="{leg_y - 3.5}" r="5.2" '
        f'fill="{t["proof_fill"]}" stroke="{t["proof_stroke"]}" stroke-width="0.9"/>'
    )
    lines.append(
        f'  <text x="{margin_x + 17}" y="{leg_y}" font-size="10.6" fill="{t["muted"]}">'
        "Proof &amp; checker code</text>"
    )
    sx2 = margin_x + 158
    lines.append(
        f'  <circle cx="{sx2 + 6}" cy="{leg_y - 3.5}" r="5.2" '
        f'fill="{t["data_fill"]}" fill-opacity="{t["data_fill_opacity"]}" '
        f'stroke="{t["data_stroke"]}" stroke-opacity="{t["data_stroke_opacity"]}" stroke-width="1"/>'
    )
    lines.append(
        f'  <text x="{sx2 + 17}" y="{leg_y}" font-size="10.6" fill="{t["muted"]}">'
        "Data &amp; shards (outer ring)</text>"
    )
    sx3 = margin_x + 332
    lines.append(
        f'  <circle cx="{sx3 + 4}" cy="{leg_y - 3.5}" r="2.0" fill="{t["proof_fill"]}"/>'
    )
    lines.append(
        f'  <text x="{sx3 + 12}" y="{leg_y}" font-size="10.6" fill="{t["muted"]}">'
        "Minimum dot (&lt; 0.1 MB)</text>"
    )

    # Header right: bottom-aligned proportional area reference circles (20 MB, 5 MB, 1 MB)
    ref_cx = width - margin_x - 84
    ref_base_y = 89.0
    for ref_mb in (20, 5, 1):
        rr = area_r(ref_mb * 1e6)
        rcy = ref_base_y - rr
        lines.append(
            f'  <circle cx="{fnum(ref_cx)}" cy="{fnum(rcy)}" r="{fnum(rr)}" '
            f'fill="none" stroke="{t["ref_stroke"]}" stroke-width="0.9" stroke-dasharray="2.5 2"/>'
        )
        top_y = ref_base_y - 2.0 * rr
        lx_end = ref_cx + 35.0
        lines.append(
            f'  <line x1="{fnum(ref_cx)}" y1="{fnum(top_y)}" x2="{fnum(lx_end)}" y2="{fnum(top_y)}" '
            f'stroke="{t["ref_stroke"]}" stroke-width="0.7" stroke-opacity="0.75"/>'
        )
        lines.append(
            f'  <text x="{fnum(lx_end + 4)}" y="{fnum(top_y + 3.2)}" font-size="9.5" '
            f'fill="{t["subtle"]}">{ref_mb} MB</text>'
        )

    lines.append(
        f'  <line x1="{margin_x}" y1="{header_h}" x2="{width - margin_x}" y2="{header_h}" '
        f'stroke="{t["hairline"]}" stroke-width="1"/>'
    )

    # Concentric disks per case
    for idx, n in enumerate(verified):
        r_idx = idx // cols
        c_idx = idx % cols
        cy, label_y, _ = row_layouts[r_idx]
        cx = margin_x + c_idx * cell_w + cell_w * 0.5
        g = groups[f"N{n}"]
        tot_b = g["bytes"]
        prf_b = g["proof_bytes"]
        dat_b = g["data_bytes"]
        r_tot = area_r(tot_b)
        r_prf = area_r(prf_b)

        lines.append(f'  <g id="N{n}">')
        if dat_b > 0:
            lines.append(
                f'    <circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(max(r_tot, 2.0))}" '
                f'fill="{t["data_fill"]}" fill-opacity="{t["data_fill_opacity"]}" '
                f'stroke="{t["data_stroke"]}" stroke-opacity="{t["data_stroke_opacity"]}" '
                f'stroke-width="1.05"/>'
            )
        if prf_b > 0:
            draw_prf_r = max(r_prf, 2.0) if dat_b == 0 else max(r_prf, 1.4)
            stroke_attr = f' stroke="{t["proof_stroke"]}" stroke-width="0.6"' if draw_prf_r >= 4.0 else ""
            lines.append(
                f'    <circle cx="{fnum(cx)}" cy="{fnum(cy)}" r="{fnum(draw_prf_r)}" '
                f'fill="{t["proof_fill"]}"{stroke_attr}/>'
            )

        file_word = "file" if g["files"] == 1 else "files"
        lines.append(
            f'    <text x="{fnum(cx)}" y="{fnum(label_y)}" text-anchor="middle" '
            f'font-size="11.8" font-weight="600" fill="{t["ink"]}">N{n}</text>'
        )
        lines.append(
            f'    <text x="{fnum(cx)}" y="{fnum(label_y + 13.5)}" text-anchor="middle" '
            f'font-size="9.6" fill="{t["muted"]}">'
            f'{escape(fmt_mb_compact(tot_b))} &#183; {g["files"]:,} {file_word}</text>'
        )
        lines.append("  </g>")

    foot_y = height - footer_h + 6
    lines.append(
        f'  <line x1="{margin_x}" y1="{foot_y}" x2="{width - margin_x}" y2="{foot_y}" '
        f'stroke="{t["hairline"]}" stroke-width="1"/>'
    )
    lines.append(
        f'  <text x="{margin_x}" y="{foot_y + 24}" font-size="10.2" fill="{t["subtle"]}">'
        "Classified by scripts/repo_stats.py (MB = 10&#8310; bytes). "
        "Source size does not reflect compile time; see data/build_profile/ for per-module costs."
        "</text>"
    )
    lines.append(
        f'  <text x="{width - margin_x}" y="{foot_y + 24}" text-anchor="end" '
        f'font-size="10.2" fill="{t["subtle"]}">n = {escape(range_label)}</text>'
    )
    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def build_outputs() -> dict[str, bytes]:
    verified, radii, configs = load_verified_data()
    groups, _ = repo_stats.collect(max(verified))
    allowed = {"Shared", "Top", *(f"N{n}" for n in verified)}
    groups = {k: v for k, v in groups.items() if k in allowed}
    outputs: dict[str, bytes] = {}
    for theme_name in ("light", "dark"):
        outputs[f"configurations-gallery-{theme_name}.svg"] = render_gallery(
            verified, radii, configs, theme_name
        ).encode("utf-8")
        outputs[f"source-footprint-{theme_name}.svg"] = render_footprint(
            verified, groups, theme_name
        ).encode("utf-8")
    return outputs


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="verify existing SVG outputs match live repository data without writing",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=DEFAULT_OUT_DIR,
        help="output directory for generated SVGs (default: docs/figures)",
    )
    args = parser.parse_args()

    out_dir = args.out_dir
    outputs = build_outputs()

    if args.check:
        stale: list[str] = []
        for name, expected in sorted(outputs.items()):
            path = out_dir / name
            if not path.is_file() or path.read_bytes() != expected:
                stale.append(name)
        if stale:
            sys.stderr.write(
                "README figures out of date: " + ", ".join(stale)
                + "\nRun: python3 -B scripts/gen_readme_figures.py\n"
            )
            return 1
        print(f"README figures check: {len(outputs)} SVGs up to date in {out_dir}")
        return 0

    out_dir.mkdir(parents=True, exist_ok=True)
    for name, content in sorted(outputs.items()):
        path = out_dir / name
        path.write_bytes(content)
        print(f"wrote {path} ({len(content):,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
