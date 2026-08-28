#!/usr/bin/env python3
"""Report the transitive import closure size of each project module.

Module load time (deserializing the imported environment) dominates the build
of this library, and it is proportional to the number of transitively imported
modules.  This script parses the `import` lines of the project and of the
Mathlib checkout and prints, for every project module in the import closure of
the module given on the command line (default `RequestProject.Main`):

    <closure size>  <module>  [heaviest single import: <import> (<size>)]

so that the modules worth trimming, and the import responsible, are visible
without running a build.
"""

import os
import re
import sys

# Mathlib uses the module system, so its imports read `public import Foo`.
IMPORT_RE = re.compile(r"^(?:public |private |meta )*import (?:all )?([A-Za-z0-9_.]+)")

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MATHLIB = os.path.join(ROOT, ".lake", "packages", "mathlib")

IMPORTS = {}


def scan(base, prefix):
    for dirpath, _dirs, files in os.walk(os.path.join(base, prefix)):
        for f in files:
            if not f.endswith(".lean"):
                continue
            p = os.path.join(dirpath, f)
            mod = os.path.relpath(p, base)[:-5].replace("/", ".")
            imps = []
            with open(p, encoding="utf-8", errors="replace") as fh:
                for line in fh:
                    m = IMPORT_RE.match(line)
                    if m:
                        imps.append(m.group(1))
            IMPORTS[mod] = imps


CACHE = {}


def closure(mod):
    """Transitive import closure of `mod`, computed iteratively."""
    if mod in CACHE:
        return CACHE[mod]
    stack = [(mod, False)]
    seen = set()
    while stack:
        m, done = stack.pop()
        if done:
            out = {m}
            for i in IMPORTS.get(m, []):
                out |= CACHE.get(i, {i})
            CACHE[m] = out
            continue
        if m in CACHE or m in seen:
            continue
        seen.add(m)
        stack.append((m, True))
        for i in IMPORTS.get(m, []):
            if i not in CACHE:
                stack.append((i, False))
    return CACHE[mod]


def main():
    scan(ROOT, "RequestProject")
    scan(MATHLIB, "Mathlib")
    IMPORTS.setdefault("Mathlib", [])
    sys.setrecursionlimit(10000)
    root = sys.argv[1] if len(sys.argv) > 1 else "RequestProject.Main"
    project = sorted(m for m in closure(root) if m.startswith("RequestProject"))
    rows = []
    for m in project:
        worst = max(
            ((i, len(closure(i))) for i in IMPORTS[m]), key=lambda t: t[1], default=("", 0)
        )
        rows.append((len(closure(m)), m, worst))
    for size, m, worst in sorted(rows, reverse=True):
        print(f"{size:6d}  {m}  <- {worst[0]} ({worst[1]})")
    print(f"\ntotal modules: {len(rows)}, summed closure: {sum(r[0] for r in rows)}")


if __name__ == "__main__":
    main()
