#!/usr/bin/env python3
"""Record builds in .lake/build_profile, or summarize the published profile.

    python3 scripts/bench_build.py [-- lake --wfail build DiskCovering.N10]
    python3 scripts/bench_build.py --summarize    # data/build_profile -> data/build_times.json

See data/build_profile/README.md for the measurement and release procedure.
"""
from collections import Counter
import csv, hashlib, json, os, pathlib, platform, re, resource, subprocess, sys, time

_SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from lean_status import verified_cases
import repo_stats

ROOT = pathlib.Path(__file__).resolve().parent.parent
LOCAL = ROOT / ".lake" / "build_profile"
PUBLISHED = ROOT / "data" / "build_profile"
BUILT = re.compile(r"Built (\S+) \(([\d.]+)(ms|s)\)")
ANSI = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
SRC = re.compile(r"(?<![\w.])(DiskCovering(?:/[^\s\"']+?)?)\.lean(?![\w.])")
CASE_MOD_RE = re.compile(r"DiskCovering\.N([1-9]\d*)(\.|$)")
TICK = os.sysconf("SC_CLK_TCK") if hasattr(os, "sysconf") else 100
IS_LINUX = os.path.isdir("/proc/self")
IS_MACOS = platform.system() == "Darwin"
POLL_INTERVAL = 0.2 if IS_LINUX else 0.5
SHARED_NATIVE_MODS = ("DiskCovering.Exact.Certificate.CompactStream", "DiskCovering.Energy.Schur.HermitianSchurNative")


def _sysctl(key):
    try:
        out = subprocess.run(["sysctl", "-n", key], capture_output=True, text=True, check=True)
        return out.stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return ""


def _is_lean_executable(argv0):
    return os.path.basename(argv0) == "lean"


def _descendant_pids(root_pid, parent_map):
    """Return {root_pid} plus all transitive descendant PIDs from a pid -> ppid map."""
    children = {}
    for pid, ppid in parent_map.items():
        children.setdefault(ppid, []).append(pid)
    allowed = {root_pid}
    stack = [root_pid]
    while stack:
        cur = stack.pop()
        for child in children.get(cur, ()):
            if child not in allowed:
                allowed.add(child)
                stack.append(child)
    return allowed


def _parse_ps_lean_processes(ps_output, root_pid=None):
    """Parse `ps -axo pid=,ppid=,rss=,time=,command=` output, filtered to descendants of root_pid."""
    rows = []
    parent_map = {}
    for line in ps_output.splitlines():
        parts = line.split(None, 4)
        if len(parts) < 5:
            continue
        try:
            pid = int(parts[0])
            ppid = int(parts[1])
        except ValueError:
            continue
        parent_map[pid] = ppid
        rows.append((pid, parts[2], parts[3], parts[4]))
    allowed = _descendant_pids(root_pid, parent_map) if root_pid is not None else None
    for pid, rss, t, cmd in rows:
        if allowed is not None and pid not in allowed:
            continue
        argv0 = cmd.split(None, 1)[0]
        m = SRC.search(cmd)
        if m and _is_lean_executable(argv0):
            try:
                tparts = [float(x) for x in t.replace("-", ":").split(":")]
                cpu = sum(v * k for v, k in zip(reversed(tparts), (1, 60, 3600, 86400)))
                yield pid, m.group(1).replace("/", "."), cpu, int(rss) / 1024
            except ValueError:
                continue


def lean_processes(root_pid=None):
    """Yield (pid, module, cpu_seconds, rss_mib) for running `lean` compiles.

    When root_pid is given, restricts strictly to root_pid and its descendants via ppid.
    Linux reports kernel peak RSS (VmHWM); macOS/ps fallback reports sampled current RSS.
    """
    if IS_LINUX:
        stats = {}
        parent_map = {}
        for pid_s in filter(str.isdigit, os.listdir("/proc")):
            try:
                pid = int(pid_s)
                stat = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
                parent_map[pid] = int(stat[1])
                stats[pid] = stat
            except (OSError, ValueError, IndexError):
                continue
        allowed = _descendant_pids(root_pid, parent_map) if root_pid is not None else None
        for pid, stat in stats.items():
            if allowed is not None and pid not in allowed:
                continue
            try:
                argv = open(f"/proc/{pid}/cmdline", "rb").read().decode(errors="replace").split("\0")
                if not argv or not _is_lean_executable(argv[0]):
                    continue
                cmd = " ".join(argv)
                m = SRC.search(cmd)
                if not m:
                    continue
                cpu = (int(stat[11]) + int(stat[12])) / TICK
                hwm = next(int(l.split()[1]) for l in open(f"/proc/{pid}/status") if l.startswith("VmHWM"))
                yield pid, m.group(1).replace("/", "."), cpu, hwm / 1024
            except (OSError, StopIteration, ValueError, IndexError):
                continue
    else:
        out = subprocess.run(["ps", "-axo", "pid=,ppid=,rss=,time=,command="], capture_output=True, text=True).stdout
        yield from _parse_ps_lean_processes(out, root_pid=root_pid)


def file_sha256(path):
    path = pathlib.Path(path)
    if not path.is_file():
        return ""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_lean_toolchain(root=ROOT):
    path = pathlib.Path(root) / "lean-toolchain"
    return path.read_text(encoding="utf-8").strip() if path.is_file() else ""


def _toolchain_version(toolchain):
    m = re.search(r":v?([0-9][^\s]*)", toolchain)
    return m.group(1) if m else toolchain.strip()


def expected_lean_modules(root=ROOT):
    root = pathlib.Path(root)
    paths = []
    top = root / "DiskCovering.lean"
    if top.is_file():
        paths.append(top)
    dc = root / "DiskCovering"
    if dc.is_dir():
        paths.extend(sorted(dc.rglob("*.lean")))
    return {".".join(p.relative_to(root).with_suffix("").parts) for p in paths}


def source_sha256(root=ROOT):
    """Deterministic SHA-256 over sorted relative path + bytes of Lean sources and config."""
    root = pathlib.Path(root)
    paths = []
    for name in ("DiskCovering.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        p = root / name
        if p.is_file():
            paths.append(p)
    dc = root / "DiskCovering"
    if dc.is_dir():
        paths.extend(dc.rglob("*.lean"))
    entries = sorted((p.relative_to(root).as_posix(), p) for p in paths)
    h = hashlib.sha256()
    for rel_str, p in entries:
        data = p.read_bytes()
        h.update(rel_str.encode("utf-8"))
        h.update(b"\0")
        h.update(str(len(data)).encode("ascii"))
        h.update(b"\0")
        h.update(data)
        h.update(b"\0")
    return h.hexdigest()


def shared_native_built_in_log(output):
    """Return True if Lake output reports building any SharedNative target or precompiled job."""
    clean = ANSI.sub("", output)
    for job, _, _ in BUILT.findall(clean):
        if job == "SharedNative" or job.startswith("SharedNative:"):
            return True
        if any(job == mod or job.startswith(mod + ":") for mod in SHARED_NATIVE_MODS):
            return True
    return False


def used_mib():
    """Machine-wide memory in use (MiB) on dedicated Linux hosts (/proc/meminfo).

    Omitted on macOS desktop hosts where unrelated resident applications dominate
    whole-machine memory; per-process Lean RSS is still sampled in modules.csv.
    """
    if IS_LINUX:
        try:
            v = {l.split(":")[0]: int(l.split()[1]) for l in open("/proc/meminfo")}
            return (v["MemTotal"] - v["MemAvailable"]) / 1024
        except (OSError, KeyError, ValueError):
            return 0.0
    return 0.0


def telemetry_metrics():
    """Identify the memory and per-process RSS telemetry source for run.json."""
    if IS_LINUX:
        return "linux_mem_available", "linux_vm_hwm"
    if IS_MACOS:
        return "omitted", "macos_ps_sampled_rss"
    return "unavailable", "ps_sampled_rss"


def machine_label():
    """Readable hardware description; BENCH_LABEL (e.g. 'Google Cloud c4d-standard-96 Spot') is prepended if set."""
    model, mem = platform.processor() or platform.machine(), None
    if IS_LINUX:
        try:
            model = next(l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name"))
            mem = int(next(l.split()[1] for l in open("/proc/meminfo") if l.startswith("MemTotal"))) / 2**20
        except (OSError, StopIteration, ValueError):
            pass
    elif IS_MACOS:
        brand = _sysctl("machdep.cpu.brand_string")
        if brand:
            model = brand
        mem_bytes = _sysctl("hw.memsize")
        if mem_bytes.isdigit():
            mem = int(mem_bytes) / 2**30
    cpu_unit = "cores" if IS_MACOS else "vCPU"
    parts = [os.environ.get("BENCH_LABEL", ""), model, f"{os.cpu_count()} {cpu_unit}"] + ([f"{mem:.0f} GiB RAM"] if mem else [])
    return ", ".join(p for p in parts if p)


def record_sample(seen, pid, mod, cpu, rss):
    """Track per-(PID, module) maximum CPU and peak RSS across polling ticks."""
    key = (pid, mod)
    prev = seen.get(key)
    if prev is None:
        seen[key] = [mod, cpu, rss]
    else:
        seen[key] = [mod, max(prev[1], cpu), max(prev[2], rss)]


def read_log_slice(logfile, start_ino, start_size):
    """Read bytes appended since (start_ino, start_size); flag truncation or rotation."""
    with logfile.open("rb") as log:
        st = os.fstat(log.fileno())
        if st.st_ino != start_ino or st.st_size < start_size:
            return "", True
        log.seek(start_size)
        return log.read().decode(errors="replace"), False


def parse_built(output):
    """Parse Lake `Built <mod> (<t>ms|s)` lines, excluding non-module native jobs (`:c.o`, `:shared`)."""
    wall = {}
    for m, v, u in BUILT.findall(ANSI.sub("", output)):
        if ":" in m:
            continue
        wall[m] = float(v) / (1000 if u == "ms" else 1)
    return wall


def expected_wall_targets(expected_cases):
    """Canonical release build target order: Shared, then N1..Nn, then DiskCovering."""
    return ["Shared", *(f"DiskCovering.N{n}" for n in expected_cases), "DiskCovering"]


def _parse_nonneg_float(value, field, context):
    try:
        v = float(value)
    except (TypeError, ValueError):
        return None, f"{context}: invalid {field} {value!r}"
    if v != v or v < 0 or v == float("inf"):
        return None, f"{context}: non-finite or negative {field} {value!r}"
    return v, None


def validate_and_compute_summary(published=PUBLISHED, expected_cases=None, *, root=ROOT, allow_source_drift=False):
    """Validate a build profile directory and compute the release summary dictionary.

    Returns (summary_dict_or_None, list_of_error_strings).
    """
    root = pathlib.Path(root)
    published = pathlib.Path(published)
    issues = []

    if expected_cases is None:
        expected_cases = sorted(verified_cases(root / "DiskCovering" / "Results.lean"))
    if not expected_cases:
        return None, ["no verified cases found in DiskCovering/Results.lean"]

    run_path = published / "run.json"
    walls_path = published / "walls.csv"
    modules_path = published / "modules.csv"
    missing_files = [p.name for p in (run_path, walls_path, modules_path) if not p.is_file()]
    if missing_files:
        return None, ["missing profile file(s): " + ", ".join(missing_files)]

    try:
        run = json.loads(run_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return None, [f"invalid run.json: {exc}"]

    with walls_path.open(newline="", encoding="utf-8") as f:
        walls = list(csv.DictReader(f))
    if not walls:
        return None, ["walls.csv is empty"]

    expected_targets = expected_wall_targets(expected_cases)
    allowed_targets = set(expected_targets)

    mode = run.get("mode")
    if mode not in ("clean", "resumed"):
        issues.append(f"run.json mode must be 'clean' or 'resumed', got {mode!r}")

    if run.get("shared_native_built") is not True:
        issues.append(
            f"run.json shared_native_built must be true, got {run.get('shared_native_built')!r}"
        )

    if run.get("exit") != 0:
        issues.append(f"run.json exit must be 0, got {run.get('exit')!r}")

    # Validate walls.csv rows, target whitelist, exit codes, and stage order.
    wall_targets = []
    last_exit = {}
    for idx, row in enumerate(walls, 1):
        target = row.get("target")
        if not target:
            issues.append(f"walls.csv row {idx}: missing target")
            continue
        wall_targets.append(target)
        for fld in ("wall_s", "cpu_s"):
            _, err = _parse_nonneg_float(row.get(fld), fld, f"walls.csv row {idx} ({target})")
            if err:
                issues.append(err)
        if row.get("peak_used_mib"):
            _, err = _parse_nonneg_float(row["peak_used_mib"], "peak_used_mib", f"walls.csv row {idx} ({target})")
            if err:
                issues.append(err)
        try:
            ex = int(row["exit"])
        except (KeyError, TypeError, ValueError):
            issues.append(f"walls.csv row {idx} ({target}): invalid exit {row.get('exit')!r}")
            ex = 1
        last_exit[target] = ex

    unknown_targets = sorted(set(wall_targets) - allowed_targets)
    if unknown_targets:
        issues.append("walls.csv contains unexpected target(s): " + ", ".join(unknown_targets))

    failed_targets = sorted(t for t, ex in last_exit.items() if ex != 0)
    if failed_targets:
        issues.append("walls.csv non-zero final exit for target(s): " + ", ".join(failed_targets))

    missing_walls = [t for t in expected_targets if t not in last_exit]
    if missing_walls:
        issues.append("walls.csv missing " + ", ".join(missing_walls))

    if mode == "clean":
        target_counts = Counter(wall_targets)
        dup_targets = sorted(t for t, c in target_counts.items() if c > 1)
        if dup_targets:
            issues.append("duplicate target rows in clean mode: " + ", ".join(dup_targets))
        nonzero_rows = [
            row.get("target") for row in walls
            if row.get("exit") not in ("0", 0)
        ]
        if nonzero_rows:
            issues.append("clean mode contains failed row(s): " + ", ".join(str(x) for x in nonzero_rows))
        if not unknown_targets and not missing_walls and not dup_targets and wall_targets != expected_targets:
            issues.append(
                "walls.csv stage order mismatch in clean mode "
                "(expected Shared, DiskCovering.N1..Nn in ascending order, then DiskCovering)"
            )
    elif mode == "resumed" and not unknown_targets and not missing_walls:
        if wall_targets[0] != "Shared":
            issues.append(f"resumed profile must begin with Shared, got {wall_targets[0]!r}")
        shared_ok_idx = next(
            (i for i, r in enumerate(walls) if r.get("target") == "Shared" and r.get("exit") in ("0", 0)),
            None,
        )
        case_indices = [
            i for i, r in enumerate(walls)
            if r.get("target", "").startswith("DiskCovering.N")
        ]
        top_indices = [i for i, r in enumerate(walls) if r.get("target") == "DiskCovering"]
        if shared_ok_idx is None or (case_indices and min(case_indices) <= shared_ok_idx):
            issues.append("resumed profile ran case target(s) before Shared succeeded")
        if case_indices and top_indices and min(top_indices) <= max(case_indices):
            issues.append("resumed profile ran DiskCovering before all case targets finished")

    # Validate modules.csv and exact live module set.
    shared, cases = {}, {}
    with modules_path.open(newline="", encoding="utf-8") as f:
        for idx, row in enumerate(csv.DictReader(f), 1):
            name = row.get("module", "")
            if not name:
                issues.append(f"modules.csv row {idx}: missing module name")
                continue
            if ":" in name:  # Exclude native compile/link rows from historical profiles too.
                continue
            _, err = _parse_nonneg_float(row.get("wall_s"), "wall_s", f"modules.csv row {idx} ({name})")
            if err:
                issues.append(err)
            for opt_fld in ("cpu_s", "peak_mib"):
                if row.get(opt_fld):
                    _, err = _parse_nonneg_float(row[opt_fld], opt_fld, f"modules.csv row {idx} ({name})")
                    if err:
                        issues.append(err)
            match = CASE_MOD_RE.match(name)
            group = cases.setdefault(match[1], {}) if match else shared
            group[name] = row  # Keep the latest sample for a rebuilt module.

    missing_modules = [f"N{n}" for n in expected_cases if str(n) not in cases]
    if missing_modules:
        issues.append("modules.csv missing " + ", ".join(missing_modules))

    csv_modules = set(shared)
    for mod_map in cases.values():
        csv_modules.update(mod_map)
    live_modules = expected_lean_modules(root)
    if csv_modules != live_modules:
        missing_live = sorted(live_modules - csv_modules)
        extra_csv = sorted(csv_modules - live_modules)
        parts = []
        if missing_live:
            sample = ", ".join(missing_live[:5]) + ("..." if len(missing_live) > 5 else "")
            parts.append(f"missing {len(missing_live)} live module(s): {sample}")
        if extra_csv:
            sample = ", ".join(extra_csv[:5]) + ("..." if len(extra_csv) > 5 else "")
            parts.append(f"extra {len(extra_csv)} stale module(s): {sample}")
        issues.append("module set mismatch (" + "; ".join(parts) + ")")

    # Validate Lean toolchain, manifest hash, and source SHA-256.
    toolchain = read_lean_toolchain(root)
    raw_lean = str(run.get("lean") or "")
    lean_parts = raw_lean.split()
    lean_version = lean_parts[2].rstrip(",") if len(lean_parts) >= 3 else raw_lean
    if toolchain:
        expected_ver = _toolchain_version(toolchain)
        if lean_version != expected_ver:
            issues.append(f"run.json Lean version {lean_version!r} != lean-toolchain {expected_ver!r}")
        run_tc = run.get("lean_toolchain")
        if not isinstance(run_tc, str) or not run_tc.strip():
            issues.append("run.json missing lean_toolchain")
        elif run_tc.strip() != toolchain:
            issues.append(f"run.json lean_toolchain {run_tc!r} != {toolchain!r}")

    run_manifest = run.get("lake_manifest_sha256")
    if not isinstance(run_manifest, str) or not re.fullmatch(r"[0-9a-f]{64}", run_manifest):
        issues.append(f"run.json missing or invalid lake_manifest_sha256 ({run_manifest!r})")
    elif not allow_source_drift:
        live_manifest = file_sha256(root / "lake-manifest.json")
        if live_manifest and run_manifest != live_manifest:
            issues.append(
                f"lake_manifest_sha256 mismatch (run.json={run_manifest[:12]}, live={live_manifest[:12]})"
            )

    run_sha = run.get("source_sha256")
    if not isinstance(run_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", run_sha):
        issues.append(f"run.json missing or invalid source_sha256 ({run_sha!r})")
    elif not allow_source_drift:
        live_sha = source_sha256(root)
        if run_sha != live_sha:
            issues.append(
                f"source_sha256 mismatch (run.json={run_sha[:12]}, live={live_sha[:12]})"
            )

    if issues:
        return None, issues

    def seconds(rows, field):
        return round(sum(float(row[field]) for row in rows), 1)

    def peak_memory(rows):
        return max((float(w["peak_used_mib"]) for w in rows if w["peak_used_mib"]), default=0)

    def total(modules, n=None, wall_target=None):
        samples = modules.values()
        cpu = [float(r["cpu_s"]) for r in samples if r["cpu_s"]]
        peak = [float(r["peak_mib"]) for r in samples if r["peak_mib"]]
        out = {}
        target = wall_target if wall_target is not None else (f"DiskCovering.N{n}" if n else None)
        mine = [w for w in walls if w["target"] == target] if target is not None else []
        if target is not None:
            out["cpu_sec"] = seconds(mine, "cpu_s")
        out["max_module_sec"] = round(max(cpu, default=0), 1)
        out["peak_single_mib"] = round(max(peak, default=0), 1)
        out["modules"] = len(modules)
        if target is not None:
            out["wall_sec"] = seconds(mine, "wall_s")
            peak_tree = peak_memory(mine)
            if peak_tree > 0:
                out["peak_tree_mib"] = peak_tree
        return out

    out = {
        "lean_version": lean_version,
        "lean_toolchain": run["lean_toolchain"].strip(),
        "mode": mode,
        "shared_native_built": True,
        "source_sha256": run_sha,
        "date": run["date"],
        "machine": run["machine"],
        "threads": int(run["lean_num_threads"] or run["cpus"]),
        "wall_sec": seconds(walls, "wall_s"),
        "cpu_sec": seconds(walls, "cpu_s"),
    }
    peak_used = peak_memory(walls)
    if peak_used > 0:
        out["peak_used_mib"] = peak_used
    out["shared"] = total(shared, wall_target="Shared")
    out["cases"] = {n: total(cases[n], n) for n in sorted(cases, key=int)}
    return out, []


def summarize(published=PUBLISHED, out_path=None, expected_cases=None, *, root=ROOT, allow_source_drift=False):
    """Compute release totals from Lake invocations and module statistics from samples."""
    published = pathlib.Path(published)
    out_path = pathlib.Path(out_path) if out_path is not None else published.parent / "build_times.json"
    out, issues = validate_and_compute_summary(
        published=published,
        expected_cases=expected_cases,
        root=root,
        allow_source_drift=allow_source_drift,
    )
    if issues:
        sys.exit("Incomplete build profile: " + "; ".join(issues) + ".")
    out_path.write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8", newline="\n")
    print(f"wrote {out_path}: {len(out['cases'])} cases, wall {out['wall_sec']} s")


def _parse_args(argv):
    opts = {
        "summarize": False,
        "allow_source_drift": False,
        "published": None,
        "out": None,
        "shared": False,
        "target": None,
        "mode": None,
        "cmd": None,
    }
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg in ("-h", "--help"):
            print(__doc__)
            sys.exit(0)
        if arg == "--":
            cmd = argv[i + 1:]
            if not cmd:
                sys.exit(__doc__)
            opts["cmd"] = cmd
            break
        if arg == "--summarize":
            opts["summarize"] = True
        elif arg == "--allow-source-drift":
            opts["allow_source_drift"] = True
        elif arg == "--published":
            i += 1
            if i >= len(argv):
                sys.exit("--published requires a directory path")
            opts["published"] = argv[i]
        elif arg == "--out":
            i += 1
            if i >= len(argv):
                sys.exit("--out requires a file path")
            opts["out"] = argv[i]
        elif arg == "--shared":
            opts["shared"] = True
        elif arg == "--target":
            i += 1
            if i >= len(argv):
                sys.exit("--target requires a label")
            opts["target"] = argv[i]
        elif arg == "--clean":
            if opts["mode"] == "resumed":
                sys.exit("--clean and --resumed are mutually exclusive")
            opts["mode"] = "clean"
        elif arg == "--resumed":
            if opts["mode"] == "clean":
                sys.exit("--clean and --resumed are mutually exclusive")
            opts["mode"] = "resumed"
        else:
            sys.exit(__doc__)
        i += 1
    if opts["shared"] and opts["cmd"] is not None:
        sys.exit("--shared cannot be combined with an explicit -- command")
    if opts["summarize"] and (opts["shared"] or opts["cmd"] is not None or opts["target"] is not None):
        sys.exit("--summarize cannot be combined with build flags")
    return opts


def _build_command_and_label(opts, root=ROOT):
    if opts["shared"]:
        shared_mods = repo_stats.shared_module_names(root)
        cmd = ["lake", "--wfail", "build", "SharedNative", *shared_mods]
        label = opts["target"] or "Shared"
        recorded_cmd = f"lake --wfail build SharedNative <Shared: {len(shared_mods)} modules>"
        return cmd, label, recorded_cmd
    cmd = opts["cmd"] or ["lake", "--wfail", "build", "DiskCovering"]
    label = opts["target"] or cmd[-1]
    return cmd, label, " ".join(cmd)


def main(argv=None):
    opts = _parse_args(sys.argv[1:] if argv is None else argv)
    if opts["summarize"]:
        published = opts["published"] if opts["published"] is not None else PUBLISHED
        return summarize(published=published, out_path=opts["out"], allow_source_drift=opts["allow_source_drift"])
    cmd, target_label, recorded_cmd = _build_command_and_label(opts, ROOT)
    LOCAL.mkdir(parents=True, exist_ok=True)
    walls = LOCAL / "walls.csv"
    modules_path = LOCAL / "modules.csv"
    run_path = LOCAL / "run.json"
    existing_profile = [p.name for p in (walls, modules_path, run_path) if p.exists()]
    if opts["shared"] and opts["mode"] != "resumed" and existing_profile:
        sys.exit(
            "Refusing to start a fresh Shared profile over existing .lake/build_profile/ "
            f"({', '.join(existing_profile)}). Remove or archive .lake/build_profile/ first, "
            "or pass --resumed to retry."
        )
    if not walls.exists() and (modules_path.exists() or run_path.exists()):
        sys.exit(
            "Inconsistent .lake/build_profile/: walls.csv is absent while "
            f"{', '.join(existing_profile)} exist(s). Remove stale profile files before starting."
        )
    prior_run = {}
    if run_path.is_file():
        try:
            prior_run = json.loads(run_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            sys.exit(f"Corrupt {run_path}; remove or archive .lake/build_profile/ before continuing.")
    pre_toolchain = read_lean_toolchain(ROOT)
    pre_manifest_sha = file_sha256(ROOT / "lake-manifest.json")
    pre_source_sha = source_sha256(ROOT)
    pre_threads = os.environ.get("LEAN_NUM_THREADS")
    if prior_run:
        if prior_run.get("source_sha256") != pre_source_sha:
            sys.exit(
                "Refusing to append to .lake/build_profile/: source_sha256 changed since the prior step "
                f"(prior={str(prior_run.get('source_sha256'))[:12]}, current={pre_source_sha[:12]}). "
                "Start from a fresh .lake/build_profile/ directory."
            )
        if prior_run.get("lean_toolchain") != pre_toolchain:
            sys.exit(
                "Refusing to append to .lake/build_profile/: lean-toolchain changed "
                f"({prior_run.get('lean_toolchain')!r} -> {pre_toolchain!r})."
            )
        if prior_run.get("lake_manifest_sha256") != pre_manifest_sha:
            sys.exit("Refusing to append to .lake/build_profile/: lake-manifest.json changed.")
        if prior_run.get("lean_num_threads") != pre_threads:
            sys.exit(
                "Refusing to append to .lake/build_profile/: LEAN_NUM_THREADS changed "
                f"({prior_run.get('lean_num_threads')!r} -> {pre_threads!r})."
            )
    new_w = not walls.exists()
    if opts["mode"] is not None:
        mode = opts["mode"]
    elif new_w:
        mode = "clean"
    else:
        mode = prior_run.get("mode") or "clean"
    seen = {}  # (pid, mod) -> [module, max_cpu, peak_rss]
    t0 = time.monotonic()
    logfile = LOCAL.parent / "bench_build.log"
    use_wait4 = hasattr(os, "wait4")
    ru0 = None if use_wait4 else resource.getrusage(resource.RUSAGE_CHILDREN)
    ru_proc = None
    with logfile.open("ab") as log:
        st0 = os.fstat(log.fileno())
        start_ino, start_size = st0.st_ino, st0.st_size
        proc = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT)
        tree = 0.0
        while True:
            if use_wait4:
                pid_done, status, ru = os.wait4(proc.pid, os.WNOHANG)
                if pid_done != 0:
                    ru_proc = ru
                    proc.returncode = os.waitstatus_to_exitcode(status)
                    break
            elif proc.poll() is not None:
                break
            for pid, mod, cpu, rss in lean_processes(root_pid=proc.pid):
                record_sample(seen, pid, mod, cpu, rss)
            tree = max(tree, used_mib())
            time.sleep(POLL_INTERVAL)
        if not use_wait4:
            proc.wait()
        log.flush()
    if ru_proc is not None:
        # Exact CPU of Lake and every process it waited for, excluding bench_build's own polling children.
        cpu_total = ru_proc.ru_utime + ru_proc.ru_stime
    else:
        ru1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu_total = ru1.ru_utime + ru1.ru_stime - ru0.ru_utime - ru0.ru_stime
    elapsed = time.monotonic() - t0
    with walls.open("a", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        if new_w:
            w.writerow(["target", "wall_s", "cpu_s", "peak_used_mib", "exit"])
        w.writerow([target_label, f"{elapsed:.1f}", f"{cpu_total:.1f}", f"{tree:.0f}" if tree else "", proc.returncode])
    output, truncated = read_log_slice(logfile, start_ino, start_size)
    if truncated:
        print(f"warning: {logfile} was truncated or replaced during the build; module timings skipped",
              file=sys.stderr)
    wall = parse_built(output)
    shared_native_built = prior_run.get("shared_native_built")
    if opts["shared"] or target_label == "Shared":
        shared_native_built = shared_native_built_in_log(output) if not truncated else False
    cpu, peak = {}, {}
    for mod, c, r in seen.values():
        cpu[mod] = cpu.get(mod, 0) + c
        peak[mod] = max(peak.get(mod, 0), r)
    path = LOCAL / "modules.csv"
    new = not path.exists()
    with path.open("a", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        if new:
            w.writerow(["module", "wall_s", "cpu_s", "peak_mib"])
        for mod in sorted(wall):
            w.writerow([mod, f"{wall[mod]:.2f}", f"{cpu[mod]:.2f}" if mod in cpu else "",
                        f"{peak[mod]:.0f}" if mod in peak else ""])
    post_source_sha = source_sha256(ROOT)
    if post_source_sha != pre_source_sha:
        sys.exit(
            "Source tree changed during the build "
            f"(before={pre_source_sha[:12]}, after={post_source_sha[:12]}); "
            "discard .lake/build_profile/ and re-run on a frozen tree."
        )
    mem_metric, rss_metric = telemetry_metrics()
    lean_ver = subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout.strip()
    run_doc = {
        "command": recorded_cmd,
        "mode": mode,
        "date": time.strftime("%Y-%m-%d"),
        "exit": proc.returncode,
        "platform": platform.system(),
        "mem_metric": mem_metric,
        "rss_metric": rss_metric,
        "machine": machine_label(),
        "cpus": os.cpu_count(),
        "lean_num_threads": pre_threads,
        "lean": lean_ver,
        "lean_toolchain": pre_toolchain,
        "lake_manifest_sha256": pre_manifest_sha,
        "source_sha256": pre_source_sha,
    }
    if shared_native_built is not None:
        run_doc["shared_native_built"] = shared_native_built
    run_path.write_text(json.dumps(run_doc, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"exit={proc.returncode} target={target_label} wall={elapsed:.0f}s modules={len(wall)} -> {path}")
    sys.exit(proc.returncode)


if __name__ == "__main__":
    main()
