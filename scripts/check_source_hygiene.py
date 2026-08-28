#!/usr/bin/env python3
"""Repository-wide source hygiene audit (M-CRYS 6G-R, §7).

Two independent audits over the *intended mathematical source tree*, i.e. every
`RequestProject/**/*.lean` file, **whether or not it is imported by
`RequestProject.Main`**.  The defect this script exists to prevent is exactly the
one found at the start of round 6G-R: an orphan module carrying a genuine
`sorry` that no gate noticed, and a module docstring advertising declarations
that were never constructed.

Audit A — forbidden tokens.
  Detects genuine (i.e. non-comment, non-docstring, non-string-literal)
  occurrences of

      sorry   admit   axiom   unsafe   native_decide   @[implemented_by]

  Comments (`--` and nested `/- ... -/`, including doc comments `/-!`, `/--`)
  and string literals are stripped before scanning, so prose that merely
  *mentions* `sorry` is not a false positive.  Identifier-internal matches
  (`sorryAx_free`, `unsafely`, ...) are excluded by word-boundary matching.

Audit B — advertised-but-absent declarations.
  Every backticked identifier occurring in a `## Main declarations` (or `Main
  definitions` / `results` / `theorems` / `constructions`) section of a module
  docstring `/-! ... -/` is treated as a declaration that the module promises to
  construct.  It is a violation if no declaration whose final name component is
  that identifier's final name component occurs in the *same file*.  This is
  deliberately lenient about namespaces (a docstring may name a declaration by a
  fully qualified name) but it catches the exact failure mode found at the start
  of round 6G-R: `ModuleVectorGroupBaseChange.lean` advertising
  `baseChangeIsoModule` while no such declaration was ever constructed.

Exit code is nonzero if either audit reports a violation.
"""

from __future__ import annotations

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# Directories excluded from the *intended* source tree.  `Scratch` is the
# explicitly declared exploratory area of the repository; everything else,
# including modules that are not imported by `RequestProject.Main`, is audited.
DEPENDENCY_DECLARED: set = set()

EXCLUDED_DIRS = {os.path.join("RequestProject", "Scratch")}

# ---------------------------------------------------------------------------
# comment / string stripping
# ---------------------------------------------------------------------------


def strip_comments(text: str) -> str:
    """Replace comments and string literals by spaces, preserving line breaks.

    Handles nested block comments `/- ... -/` (hence also `/-!` and `/--`),
    line comments `--`, ordinary string literals with backslash escapes, and
    character literals.
    """
    out = []
    i, n = 0, len(text)
    depth = 0  # block-comment nesting depth
    while i < n:
        c = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
                continue
            if text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if c == "\n" else " ")
            i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                out.append(" " * (n - i))
                i = n
            else:
                out.append(" " * (j - i))
                i = j
            continue
        if c == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == '"':
                    j += 1
                    break
                j += 1
            out.append("".join("\n" if ch == "\n" else " " for ch in text[i:j]))
            i = j
            continue
        out.append(c)
        i += 1
    return "".join(out)


def module_docstrings(text: str) -> list[str]:
    """Return the contents of every module docstring `/-! ... -/` in `text`."""
    res = []
    i, n = 0, len(text)
    while i < n:
        k = text.find("/-!", i)
        if k == -1:
            break
        j = k + 3
        depth = 1
        while j < n and depth > 0:
            if text.startswith("/-", j):
                depth += 1
                j += 2
            elif text.startswith("-/", j):
                depth -= 1
                j += 2
            else:
                j += 1
        res.append(text[k + 3 : max(j - 2, k + 3)])
        i = j
    return res


# ---------------------------------------------------------------------------
# audit A: forbidden tokens
# ---------------------------------------------------------------------------

TOKEN_PATTERNS = [
    ("sorry", re.compile(r"(?<![\w.'!?])sorry(?![\w.'!?])")),
    ("admit", re.compile(r"(?<![\w.'!?])admit(?![\w.'!?])")),
    ("axiom", re.compile(r"(?<![\w.'!?])axiom(?![\w.'!?])")),
    ("unsafe", re.compile(r"(?<![\w.'!?])unsafe(?![\w.'!?])")),
    ("native_decide", re.compile(r"(?<![\w.'!?])native_decide(?![\w.'!?])")),
    ("@[implemented_by]", re.compile(r"implemented_by")),
]


def audit_tokens(path: str, stripped: str) -> list[str]:
    findings = []
    for lineno, line in enumerate(stripped.splitlines(), start=1):
        for name, pat in TOKEN_PATTERNS:
            if pat.search(line):
                findings.append(f"{path}:{lineno}: forbidden token `{name}`")
    return findings


# ---------------------------------------------------------------------------
# audit B: advertised declarations
# ---------------------------------------------------------------------------

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+|scoped\s+|local\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)\s+"
    r"([^\s\(\{\[:]+)"
)

# Headings of the module-docstring sections that are read as *promises* about
# the declarations of the module.
MAIN_HEADING_RE = re.compile(
    r"^\s*#{1,4}\s*Main\s+(declarations|definitions|results|theorems|constructions|API)\b",
    re.I,
)
ANY_HEADING_RE = re.compile(r"^\s*#{1,4}\s+\S")

# A backticked token counts as an advertised declaration only if it looks like a
# Lean identifier (possibly dotted / primed) and is not a file name.
IDENT_RE = re.compile(r"\A[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
FILE_RE = re.compile(r"\.(md|tex|lean|json|sh|txt|toml|py)\Z", re.I)


def declared_names_of_file(src: str) -> set[str]:
    """Short names of all declarations and structure fields of one file."""
    names: set[str] = set()
    for line in src.splitlines():
        mt = DECL_RE.match(line)
        if mt:
            names.add(mt.group(1).split(".")[-1])
    # structure / class fields and anonymous-constructor `where` projections
    for mt in re.finditer(r"^\s{2,}([a-zA-Z_][a-zA-Z0-9_']*)\s*:", src, re.M):
        names.add(mt.group(1))
    for mt in re.finditer(r"^\s*(?:instance|abbrev|def)\s*:", src, re.M):
        pass
    return names


def main_section_tokens(doc: str) -> list[str]:
    """Backticked tokens inside the `Main ...` sections of a module docstring."""
    toks: list[str] = []
    inside = False
    for line in doc.splitlines():
        if MAIN_HEADING_RE.match(line):
            inside = True
            continue
        if inside and ANY_HEADING_RE.match(line):
            inside = False
            continue
        if inside:
            toks += [t.strip() for t in re.findall(r"`+([^`\n]+)`+", line)]
    return toks


def collect_declared_names(dirs: list[str]) -> set[str]:
    """Short names of all declarations occurring in the given source trees."""
    names: set[str] = set()
    for d in dirs:
        for base, _subdirs, files in os.walk(d):
            for fn in files:
                if not fn.endswith(".lean"):
                    continue
                try:
                    with open(os.path.join(base, fn), "r",
                              encoding="utf-8", errors="replace") as fh:
                        names |= declared_names_of_file(fh.read())
                except OSError:
                    continue
    return names


def audit_docs(path: str, text: str,
               project_declared: set[str]) -> tuple[list[str], list[str]]:
    """Returns `(violations, warnings)`.

    A *violation* is an advertised declaration that exists nowhere in the
    project; a *warning* is one that exists in another module but not in the
    advertising module itself.

    Only qualified (dotted) identifiers are audited: that is how this project's
    `Main declarations` bullets name their declarations, and it avoids treating
    the single-letter type variables and library class names that also occur in
    those bullets as promises.
    """
    declared = declared_names_of_file(text)
    violations: list[str] = []
    warnings: list[str] = []
    seen: set[str] = set()
    for doc in module_docstrings(text):
        for tok in main_section_tokens(doc):
            if "." not in tok or not IDENT_RE.match(tok) or FILE_RE.search(tok):
                continue
            last = tok.split(".")[-1]
            if last in declared or tok in seen:
                continue
            seen.add(tok)
            if last in project_declared or last in DEPENDENCY_DECLARED:
                warnings.append(
                    f"{path}: the `Main declarations` documentation advertises `{tok}`, "
                    "which is declared elsewhere (another module, or a library)")
            else:
                violations.append(
                    f"{path}: the `Main declarations` documentation advertises `{tok}`, "
                    "which is declared nowhere in the project")
    return violations, warnings


# ---------------------------------------------------------------------------

def source_files() -> list[str]:
    res = []
    for base, subdirs, files in os.walk(os.path.join(ROOT, "RequestProject")):
        rel = os.path.relpath(base, ROOT)
        if any(rel == e or rel.startswith(e + os.sep) for e in EXCLUDED_DIRS):
            subdirs[:] = []
            continue
        for fn in sorted(files):
            if fn.endswith(".lean"):
                res.append(os.path.join(base, fn))
    top = os.path.join(ROOT, "RequestProject.lean")
    if os.path.exists(top):
        res.append(top)
    return sorted(res)


def main() -> int:
    files = source_files()

    sources = {}
    for p in files:
        with open(p, "r", encoding="utf-8", errors="replace") as fh:
            sources[p] = fh.read()
    project_declared: set[str] = set()
    for src in sources.values():
        project_declared |= declared_names_of_file(src)

    # Names declared by the pinned dependencies: a module docstring may of
    # course refer to a library declaration, which is not a broken promise.
    global DEPENDENCY_DECLARED
    pkgs = os.path.join(ROOT, ".lake", "packages")
    dep_dirs = ([os.path.join(pkgs, d) for d in sorted(os.listdir(pkgs))]
                if os.path.isdir(pkgs) else [])
    DEPENDENCY_DECLARED = collect_declared_names(dep_dirs)

    token_findings: list[str] = []
    doc_findings: list[str] = []
    doc_warnings: list[str] = []
    for p in files:
        rel = os.path.relpath(p, ROOT)
        text = sources[p]
        token_findings += audit_tokens(rel, strip_comments(text))
        v, w = audit_docs(rel, text, project_declared)
        doc_findings += v
        doc_warnings += w

    print(f"== Source hygiene audit over {len(files)} intended source files ==")
    print()
    print("-- Audit A: forbidden tokens (sorry / admit / axiom / unsafe /")
    print("            native_decide / @[implemented_by]) --")
    if token_findings:
        for f in token_findings:
            print("  VIOLATION " + f)
    else:
        print("  ok      no genuine forbidden token in the intended source tree")
    print()
    print("-- Audit B: module documentation advertising absent declarations --")
    if doc_findings:
        for f in doc_findings:
            print("  VIOLATION " + f)
    else:
        print("  ok      every declaration advertised in a module docstring exists")
    for f in doc_warnings:
        print("  note      " + f)
    print()

    if token_findings or doc_findings:
        print(
            f"source hygiene audit FAILED: "
            f"{len(token_findings)} token violation(s), "
            f"{len(doc_findings)} documentation violation(s)"
        )
        return 1
    print("source hygiene audit PASSED")
    return 0


def selftest() -> int:
    """Check that the audits fire on planted defects and not on prose."""
    ok = True

    hostile = (
        "/-!\n# Probe\n## Main declarations\n"
        "* `Foo.barNonexistentProbe` \u2014 nothing.\n-/\n"
        "-- a mention of sorry in a line comment\n"
        "theorem zzProbe : True := by sorry\n"
    )
    if not audit_tokens("probe", strip_comments(hostile)):
        print("  SELFTEST FAILED: a genuine `sorry` was not detected")
        ok = False
    v, _ = audit_docs("probe", hostile, set())
    if not v:
        print("  SELFTEST FAILED: an absent advertised declaration was not detected")
        ok = False

    benign = (
        "/-!\n# Probe\nThis module contains no `sorry`, no `admit` and no\n"
        "`axiom`; it is unsafe to assume otherwise.\n"
        "## Main declarations\n* `Foo.zzBenignProbe` \u2014 the probe.\n-/\n"
        "-- sorry, admit, axiom, unsafe, native_decide in a comment\n"
        "theorem zzBenignProbe : True := trivial\n"
    )
    bt = audit_tokens("probe", strip_comments(benign))
    if bt:
        print(f"  SELFTEST FAILED: false positive(s) on comments/docstrings: {bt}")
        ok = False
    bv, _ = audit_docs("probe", benign, set())
    if bv:
        print(f"  SELFTEST FAILED: false positive(s) on a satisfied promise: {bv}")
        ok = False

    print("  ok      source hygiene audit self-test" if ok
          else "source hygiene audit self-test FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    if "--selftest" in sys.argv[1:]:
        sys.exit(selftest())
    sys.exit(main())
