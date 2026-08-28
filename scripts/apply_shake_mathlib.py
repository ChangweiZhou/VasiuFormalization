#!/usr/bin/env python3
"""Apply only the *Mathlib* import suggestions produced by `lake exe shake`.

`lake exe shake --force RequestProject.Main > shake.log` reports, per module,
which imports are redundant and which finer imports replace them.  This script
applies exclusively the `Mathlib` part of those suggestions: a blanket
`import Mathlib` is replaced by the specific Mathlib modules that are actually
used, and the "instead import ... in <module>" directives are honoured for
Mathlib modules.  Project imports are never removed, so the deliberate
re-export structure of the capstone and of the interface modules is preserved.

Usage: python3 scripts/apply_shake_mathlib.py /tmp/shake.log
"""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def parse(logfile):
    blocks = []
    cur = None
    for line in open(logfile):
        line = line.rstrip("\n")
        m = re.match(r"^(/.*\.lean):$", line)
        if m:
            cur = {"file": m.group(1), "remove": [], "add": [], "instead": []}
            blocks.append(cur)
            continue
        if cur is None:
            continue
        m = re.match(r"^  remove #\[(.*)\]$", line)
        if m:
            cur["remove"] = [x.strip() for x in m.group(1).split(",") if x.strip()]
            continue
        m = re.match(r"^  add #\[(.*)\]$", line)
        if m:
            cur["add"] = [x.strip() for x in m.group(1).split(",") if x.strip()]
            continue
        m = re.match(r"^    import \[(.*)\] in (\S+)$", line)
        if m:
            mods = [x.strip() for x in m.group(1).split(",") if x.strip()]
            cur["instead"].append((mods, m.group(2)))
            continue
    return blocks


def is_mathlib(m):
    return m == "Mathlib" or m.startswith("Mathlib.")


def edit(path, remove, add):
    """Remove the given import lines and add the given ones, keeping order."""
    lines = open(path).read().split("\n")
    last = -1
    for i, line in enumerate(lines):
        if line.startswith("import "):
            last = i
    head = lines[: last + 1] if last >= 0 else []
    tail = lines[last + 1 :] if last >= 0 else lines
    imports = [l.split()[1] for l in head if l.startswith("import ")]
    kept = [m for m in imports if m not in remove]
    for m in add:
        if m not in kept:
            kept.append(m)
    mathlib = sorted(m for m in kept if is_mathlib(m))
    other = [m for m in kept if not is_mathlib(m)]
    new = ["import " + m for m in mathlib + other]
    if new == [l for l in head if l.startswith("import ")] and last >= 0:
        return False
    open(path, "w").write("\n".join(new + tail))
    return True


def main():
    blocks = parse(sys.argv[1])
    extra = {}
    plan = {}
    for b in blocks:
        # Only the blanket `import Mathlib` is ever removed: shake does not see
        # tactic or notation dependencies, so finer removals are unsafe.
        rm = [m for m in b["remove"] if m == "Mathlib"]
        if not rm:
            continue
        adds = [m for m in b["add"] if is_mathlib(m)]
        plan.setdefault(b["file"], ([], []))
        plan[b["file"]][0].extend(rm)
        plan[b["file"]][1].extend(adds)
        for mods, downstream in b["instead"]:
            mods = [m for m in mods if is_mathlib(m)]
            if mods:
                p = os.path.join(ROOT, downstream.replace(".", "/") + ".lean")
                extra.setdefault(p, []).extend(mods)
    changed = 0
    for path, (rm, adds) in plan.items():
        adds = adds + extra.pop(path, [])
        if edit(path, set(rm), sorted(set(adds))):
            changed += 1
    for path, adds in extra.items():
        if os.path.exists(path) and edit(path, set(), sorted(set(adds))):
            changed += 1
    print("updated", changed, "modules")


if __name__ == "__main__":
    main()
