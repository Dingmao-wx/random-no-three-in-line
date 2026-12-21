"""Recompile each registered source into an isolated directory, in DAG order.

In an environment with Lean 4.19.0 and LEAN_PATH pointing at Mathlib, run
python verify_full.py. On this Windows workspace verify.ps1 also works
without Python or a preset LEAN_PATH.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import os, re, subprocess, sys, time

here = Path(__file__).resolve().parent
os.chdir(here)
work = (here.parent / "tmp" / "lean").resolve()
output = work / "rebuild"
(output / "RandomGrid").mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env["TMP"] = env["TEMP"] = str(work)
paths = env.get("LEAN_PATH", "").split(os.pathsep)
# Keep Mathlib and third-party libraries in .lake/packages. Only the
# current project's normal build output must be excluded.
env["LEAN_PATH"] = os.pathsep.join([str(output)] + [
    p for p in paths if p and Path(p).resolve() != here
    and not Path(p).resolve().is_relative_to(here / ".lake" / "build")])
lean = ["lean", "-j2"]
version = subprocess.check_output(["lean", "--version"], env=env, encoding="utf-8")
if "version 4.19.0," not in version:
    raise RuntimeError(version)
print(version.strip(), flush=True)
pattern = re.compile(r"^import RandomGrid\.(\w+)\s*$", re.M)
def modules():
    names = pattern.findall(Path("RandomGrid.lean").read_text(encoding="utf-8-sig"))
    files = {p.stem for p in Path("RandomGrid").glob("*.lean")}
    if files != set(names) or len(names) != len(files):
        raise ValueError(("Check root imports", files.symmetric_difference(names)))
    deps = {}
    for name in names:
        text = Path(f"RandomGrid/{name}.lean").read_text(encoding="utf-8-sig")
        needed = set(pattern.findall(text))
        if not needed <= deps.keys():
            raise ValueError((name, "unregistered or out-of-order imports", needed - deps.keys()))
        deps[name] = needed
    return deps
def run(args):
    r = subprocess.run(lean + args, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if r.returncode or "sorryAx" in r.stdout:
        print(r.stdout, flush=True)
        raise RuntimeError(args)
    return r.stdout
def build(name):
    path = "RandomGrid/" + name
    return run(["-o", str(output / (path + ".olean")), path + ".lean"])
def main():
    deps = modules()
    done, running = set(), {}
    if sys.argv[1:] == ["--resume"]:
        for name, parents in deps.items():
            obj = output / "RandomGrid" / (name + ".olean")
            src = Path("RandomGrid") / (name + ".lean")
            if not (parents <= done and obj.is_file()):
                continue
            built = obj.stat().st_mtime_ns
            if built < src.stat().st_mtime_ns:
                continue
            if all(built >= (output / "RandomGrid" / (p + ".olean")).stat().st_mtime_ns
                   for p in parents):
                done.add(name)
        print("Resuming with", len(done), "current objects", flush=True)
    elif sys.argv[1:]:
        raise SystemExit("Usage: python verify_full.py [--resume]")
    workers = int(os.environ.get("LEAN_BUILD_JOBS", "4"))
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while True:
            distance = {name: 0 for name in deps}
            for name in reversed(deps):
                for parent in deps[name]:
                    distance[parent] = max(distance[parent], distance[name] + 1)
            ready = [n for n in deps if n not in done and n not in running.values()
                     and deps[n] <= done]
            for n in sorted(ready, key=distance.get, reverse=True)[:workers-len(running)]:
                running[pool.submit(build, n)] = n
            if not running:
                fresh = modules()
                if set(fresh) == done:
                    break
                if not done <= fresh.keys():
                    raise ValueError("Source list changed")
                deps = fresh
                continue
            for job in wait(running, return_when=FIRST_COMPLETED)[0]:
                name = running.pop(job)
                log = job.result()
                if log.strip():
                    print(log, flush=True)
                done.add(name)
                print("OK", name, len(done), "/", len(deps), int(time.monotonic()-start), flush=True)
    print(run(["-o", str(output / "RandomGrid.olean"), "RandomGrid.lean"]), flush=True)
    print("Auditing", len(done), "modules", flush=True)
    report = run(["Audit.lean"])
    (work / "audit-full.txt").write_text(report, encoding="utf-8")
    required = Path("Audit.lean").read_text(encoding="utf-8-sig").count("#print axioms")
    lines = [s for s in report.splitlines() if s.strip()]
    if len(lines) != required or any(not s.endswith(
            "depends on axioms: [propext, Classical.choice, Quot.sound]") for s in lines):
        raise ValueError("Inspect audit-full.txt")
    print("Verified", len(done), "modules and", len(lines), "axiom checks", flush=True)
if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
