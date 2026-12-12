#!/usr/bin/env python3
"""Record builds in .lake/build_profile, or summarize the published profile.

    python3 scripts/bench_build.py [-- lake --wfail build DiskCovering.N10]
    python3 scripts/bench_build.py --summarize    # data/build_profile -> data/build_times.json

See data/build_profile/README.md for the measurement and release procedure.
"""
import csv, json, os, pathlib, platform, re, resource, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parent.parent
LOCAL = ROOT / ".lake" / "build_profile"
PUBLISHED = ROOT / "data" / "build_profile"
BUILT = re.compile(r"Built (\S+) \(([\d.]+)(ms|s)\)")
SRC = re.compile(r"(DiskCovering/\S+?)\.lean")
TICK = os.sysconf("SC_CLK_TCK") if hasattr(os, "sysconf") else 100


def lean_processes():
    """Yield (pid, module, cpu_seconds, rss_mib) for running `lean` compiles."""
    if os.path.isdir("/proc/self"):
        for pid in filter(str.isdigit, os.listdir("/proc")):
            try:
                cmd = open(f"/proc/{pid}/cmdline", "rb").read().decode(errors="replace").replace("\0", " ")
                m = SRC.search(cmd)
                if not m or "/lean " not in cmd + " ":
                    continue
                stat = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
                cpu = (int(stat[11]) + int(stat[12])) / TICK
                hwm = next(int(l.split()[1]) for l in open(f"/proc/{pid}/status") if l.startswith("VmHWM"))
                yield int(pid), m.group(1).replace("/", "."), cpu, hwm / 1024
            except (OSError, StopIteration, ValueError, IndexError):
                continue
    else:
        out = subprocess.run(["ps", "-axo", "pid=,rss=,time=,command="], capture_output=True, text=True).stdout
        for line in out.splitlines():
            m = SRC.search(line)
            if m and "/lean " in line:
                pid, rss, t = line.split(None, 3)[:3]
                parts = [float(x) for x in t.replace("-", ":").split(":")]
                cpu = sum(v * k for v, k in zip(reversed(parts), (1, 60, 3600, 86400)))
                yield int(pid), m.group(1).replace("/", "."), cpu, int(rss) / 1024


def used_mib():
    """Machine-wide memory in use (MemTotal - MemAvailable), Linux only."""
    try:
        v = {l.split(":")[0]: int(l.split()[1]) for l in open("/proc/meminfo")}
        return (v["MemTotal"] - v["MemAvailable"]) / 1024
    except (OSError, KeyError):
        return 0.0


def machine_label():
    """Readable hardware description; BENCH_LABEL (e.g. 'Google Cloud c4d-standard-96 Spot') is prepended if set."""
    model, mem = platform.processor() or platform.machine(), None
    try:
        model = next(l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name"))
        mem = int(next(l.split()[1] for l in open("/proc/meminfo") if l.startswith("MemTotal"))) / 2**20
    except (OSError, StopIteration):
        pass
    parts = [os.environ.get("BENCH_LABEL", ""), model, f"{os.cpu_count()} vCPU"] + ([f"{mem:.0f} GiB RAM"] if mem else [])
    return ", ".join(p for p in parts if p)


def summarize():
    """Compute release totals from Lake invocations and module statistics from samples."""
    run = json.loads((PUBLISHED / "run.json").read_text())
    shared, cases = {}, {}
    with (PUBLISHED / "modules.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            name = row["module"]
            if ":" in name:  # Native compile and link jobs are included in the Lake timings.
                continue
            match = re.match(r"DiskCovering\.N(\d+)(\.|$)", name)
            group = cases.setdefault(match[1], {}) if match else shared
            group[name] = row  # Keep the latest sample for a rebuilt module.
    with (PUBLISHED / "walls.csv").open(newline="") as f:
        walls = list(csv.DictReader(f))
    last_exit = {row["target"]: int(row["exit"]) for row in walls}
    if run["exit"] or any(last_exit.values()) or not walls:
        sys.exit("Incomplete build profile: check the last exit code for each target.")

    def seconds(rows, field):
        return round(sum(float(row[field]) for row in rows), 1)

    def peak_memory(rows):
        return max((float(w["peak_used_mib"]) for w in rows if w["peak_used_mib"]), default=0)

    def total(modules, n=None):
        samples = modules.values()
        cpu = [float(r["cpu_s"]) for r in samples if r["cpu_s"]]
        peak = [float(r["peak_mib"]) for r in samples if r["peak_mib"]]
        out = {}
        if n:
            mine = [w for w in walls if w["target"] == f"DiskCovering.N{n}"]
            out["cpu_sec"] = seconds(mine, "cpu_s")
        out["max_module_sec"] = round(max(cpu, default=0), 1)
        out["peak_single_mib"] = round(max(peak, default=0), 1)
        out["modules"] = len(modules)
        if n:
            out["wall_sec"] = seconds(mine, "wall_s")
            out["peak_tree_mib"] = peak_memory(mine)
        return out

    out = {"lean_version": run["lean"].split()[2].rstrip(","), "date": run["date"], "machine": run["machine"],
           "threads": int(run["lean_num_threads"] or run["cpus"]),
           "wall_sec": seconds(walls, "wall_s"),
           "cpu_sec": seconds(walls, "cpu_s"),
           "peak_used_mib": peak_memory(walls),
           "shared": total(shared), "cases": {n: total(cases[n], n) for n in sorted(cases, key=int)}}
    (PUBLISHED.parent / "build_times.json").write_text(json.dumps(out, indent=1) + "\n")
    print(f"wrote data/build_times.json: {len(cases)} cases, wall {out['wall_sec']} s")


def main():
    args = sys.argv[1:]
    if args == ["--summarize"]:
        return summarize()
    if args in (["-h"], ["--help"]):
        print(__doc__)
        return
    if args and (args[0] != "--" or len(args) == 1):
        sys.exit(__doc__)
    cmd = args[1:] or ["lake", "--wfail", "build", "DiskCovering"]
    LOCAL.mkdir(parents=True, exist_ok=True)
    seen = {}  # pid -> [module, cpu, rss]
    t0 = time.monotonic()
    logfile = LOCAL.parent / "bench_build.log"
    start = logfile.stat().st_size if logfile.exists() else 0
    ru0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    with logfile.open("a") as log:
        proc = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT)
    tree = 0.0
    while proc.poll() is None:
        for pid, mod, cpu, rss in lean_processes():
            seen[pid] = [mod, cpu, rss]
        tree = max(tree, used_mib())
        time.sleep(0.2)
    proc.wait()
    ru1 = resource.getrusage(resource.RUSAGE_CHILDREN)   # CPU of Lake and every process it waited for (exact, unlike sampling)
    cpu_total = ru1.ru_utime + ru1.ru_stime - ru0.ru_utime - ru0.ru_stime
    walls = LOCAL / "walls.csv"
    new_w = not walls.exists()
    with walls.open("a", newline="") as f:
        w = csv.writer(f)
        if new_w:
            w.writerow(["target", "wall_s", "cpu_s", "peak_used_mib", "exit"])
        w.writerow([cmd[-1], f"{time.monotonic() - t0:.1f}", f"{cpu_total:.1f}", f"{tree:.0f}" if tree else "", proc.returncode])
    wall = {}
    with logfile.open("rb") as log:
        log.seek(start)
        output = log.read().decode(errors="replace")
    for m, v, u in BUILT.findall(output):
        wall[m] = float(v) / (1000 if u == "ms" else 1)
    cpu, peak = {}, {}
    for mod, c, r in seen.values():
        cpu[mod] = cpu.get(mod, 0) + c
        peak[mod] = max(peak.get(mod, 0), r)
    path = LOCAL / "modules.csv"
    new = not path.exists()
    with path.open("a", newline="") as f:
        w = csv.writer(f)
        if new:
            w.writerow(["module", "wall_s", "cpu_s", "peak_mib"])
        for mod in sorted(wall):
            w.writerow([mod, f"{wall[mod]:.2f}", f"{cpu[mod]:.2f}" if mod in cpu else "",
                        f"{peak[mod]:.0f}" if mod in peak else ""])
    (LOCAL / "run.json").write_text(json.dumps({
        "command": " ".join(cmd), "date": time.strftime("%Y-%m-%d"), "exit": proc.returncode,
        "machine": machine_label(), "cpus": os.cpu_count(),
        "lean_num_threads": os.environ.get("LEAN_NUM_THREADS"),
        "lean": subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout.strip()}, indent=2) + "\n")
    print(f"exit={proc.returncode} wall={time.monotonic() - t0:.0f}s modules={len(wall)} -> {path}")
    sys.exit(proc.returncode)


if __name__ == "__main__":
    main()
