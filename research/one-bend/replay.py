"""Rebuild the checkpoint in a fresh output directory with a pinned Lean 4.35.0 cache."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import re
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", required=True, type=Path)
parser.add_argument("--lean-path", default=os.environ.get("LEAN_PATH"))
parser.add_argument("--jobs", type=int, default=4)
args = parser.parse_args()
if not args.lean_path or args.jobs < 1:
    parser.error("Supply the pinned Mathlib LEAN_PATH and a positive job count.")

source = Path(__file__).resolve().parent / "source"
output = args.output.resolve()
output.mkdir(parents=True, exist_ok=False)
build = output / "build"
logs = output / "logs"
build.mkdir()
logs.mkdir()
env = os.environ.copy()
env["LEAN_PATH"] = str(build) + os.pathsep + args.lean_path
modules = {
    ".".join(path.relative_to(source).with_suffix("").parts): path
    for path in source.rglob("*.lean")
}
imports = {
    name: set(re.findall(r"^\s*(?:public\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)",
                         path.read_text(), flags=re.MULTILINE)) & modules.keys()
    for name, path in modules.items()
}

def compile_module(name):
    relative = Path(name.replace(".", "/") + ".lean")
    obj = build / relative.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    log = logs / (name + ".log")
    with log.open("w") as stream:
        try:
            result = subprocess.run(
                ["elan", "run", "leanprover/lean4:v4.35.0", "lean",
                 "--trust=0", "-DwarningAsError=true", "-o", str(obj), str(relative)],
                cwd=source, env=env, stdout=stream, stderr=subprocess.STDOUT,
                timeout=180,
            )
            status = result.returncode
        except subprocess.TimeoutExpired:
            status = "timeout"
    return {"module": name, "exit": status, "seconds": round(time.monotonic() - started, 2)}

started = time.monotonic()
pending = set(modules)
results = {}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as workers:
    while pending:
        failures = {name for name, result in results.items() if result["exit"] != 0}
        blocked = {name for name in pending if imports[name] & failures}
        for name in blocked:
            results[name] = {"module": name, "exit": "dependency failed"}
        pending -= blocked
        ready = sorted(name for name in pending if imports[name] <= results.keys())
        if not ready:
            if blocked:
                continue
            break
        batch = ready[:args.jobs]
        for result in workers.map(compile_module, batch):
            name = result["module"]
            results[name] = result
            pending.remove(name)
            print(name, result["exit"], flush=True)

report = {
    "elapsed_seconds": round(time.monotonic() - started, 2),
    "module_count": len(modules),
    "successful": sum(result["exit"] == 0 for result in results.values()),
    "remaining": sorted(pending),
    "results": list(results.values()),
}
(output / "result.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({key: value for key, value in report.items() if key != "results"}))
if report["successful"] != len(modules):
    raise SystemExit(1)
print((logs / "Solution.log").read_text())
