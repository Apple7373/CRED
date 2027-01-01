"""Single-layer ticket entry point. A static build may serve only one (w, L)."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def parameters(den):
    """den is the initial density denominator. 10001..10005 are distribution IDs."""
    if not isinstance(den, int) or isinstance(den, bool) or den < 1:
        raise ValueError("expected a positive integer density denominator")
    return (4096, 256) if den == 10000 else (512, 384)


def plan(specs, memory=False):
    groups = {}
    for spec in specs:
        # The native driver builds the graph once, before loading any candidate set.
        fields = spec.split(":")
        if (len(fields) != 4 or not re.fullmatch(r"[0-5]", fields[0])
                or not all(re.fullmatch(r"[1-9][0-9]*", v) and int(v) <= 2147483647
                           for v in fields[1:3])
                or not re.fullmatch(r"[a-z]+(?:\.[bpa])?", fields[3])):
            raise ValueError("expected seed_index:den:k:task, got " + spec)
        key = parameters(int(fields[1]))
        groups.setdefault(key, []).append(spec)
    batches = []
    for (w, limit), tasks in groups.items():
        tag = f"{w}-{limit}"
        # Preserve the process names recognized by the server's resource monitor.
        exe = tag + "/ticketbatch" + ("_mem" if memory else "")
        batches.append(dict(w=w, L=limit, tag=tag, program=exe, tasks=tasks))
    return batches


def launch(graph, batches):
    # Keep the original data, graph and admission paths, but never read old result
    # files as completion markers. Free the previous index before changing profiles.
    for batch in batches:
        tag = batch["tag"]
        env = os.environ.copy()
        env["R14_REV"] = "density-" + tag
        env["R14_OUT"] = str(Path(env.get("R14_OUT") or HERE / "raw") / tag)
        if env.get("R14_STATIC"):
            env["R14_STATIC"] += "." + tag
        if graph == "CHN":
            env.setdefault("R14_GRAPH_DIR", "data/chn_graph")
        command = [str(HERE / "bin" / batch["program"]), graph, *batch["tasks"]]
        rc = subprocess.run(command, cwd=ROOT, env=env).returncode
        if rc:
            return rc if rc > 0 else 128 - rc
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true", help="print settings without starting a graph program")
    parser.add_argument("--memory", action="store_true", help="use the separate heap measurement program")
    parser.add_argument("graph")
    parser.add_argument("specs", nargs="+", metavar="seed_index:den:k:task")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9_-]+", args.graph):
        parser.error("invalid graph name")
    try:
        batches = plan(args.specs, args.memory)
    except ValueError as error:
        parser.error(str(error))
    if args.plan:
        print(json.dumps(dict(graph=args.graph, batches=batches)))
        return 0
    return launch(args.graph, batches)


if __name__ == "__main__":
    sys.exit(main())
