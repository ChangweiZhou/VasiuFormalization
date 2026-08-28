#!/usr/bin/env bash
# Textual source-fidelity guards for the Messing carrier (round M-CRYS 5C).
#
# These complement the machine-checked guards in
# RequestProject/Audit/MessingCarrierSourceFidelityGuards.lean.  They fail
# (exit 1) if the source-facing path of Va3 §5.2.2 regresses.
#
# Usage: scripts/check_messing_carrier_fidelity.sh   (from the project root)

set -u
cd "$(dirname "$0")/.."
status=0

fail() { echo "FAIL: $1"; status=1; }
ok()   { echo "ok:   $1"; }

SRC="RequestProject/Crystalline/MessingVectorExtension.lean \
     RequestProject/Crystalline/MessingDieudonneCarrier.lean"

# (M1) The source-facing files must not reintroduce the arbitrary vector-group
#      class or the Lie-algebra datum.
for name in LieAlgebraDatum UniversalVectorExtensionTower MessingDieudonneCrystalData; do
  if grep -qw "$name" $SRC; then
    fail "quarantined identifier '$name' appears in the source-facing carrier files"
  else
    ok "quarantined identifier '$name' absent from the source-facing carrier files"
  fi
done

# (The generic `CategoricalVectorExtension` abbreviation is allowed to keep the
#  `Vec` parameter: it is explicitly *not* the source-facing notion.)
if grep -nw 'Vec' RequestProject/Crystalline/MessingDieudonneCarrier.lean | grep -v '`Vec`' >/dev/null; then
  fail "an arbitrary vector-group class parameter is back in the Dieudonné carrier"
elif grep -A6 'structure MessingVectorExtension' \
       RequestProject/Crystalline/MessingVectorExtension.lean | grep -qw 'Vec'; then
  fail "an arbitrary vector-group class parameter is back in MessingVectorExtension"
else
  ok "no arbitrary vector-group class parameter in the source-facing carrier"
fi

# (M2) The Messing extension must keep its fppf exactness fields.
for field in proj_flat proj_surjective proj_locallyOfFinitePresentation; do
  if grep -q "$field" RequestProject/Crystalline/MessingVectorExtension.lean; then
    ok "MessingVectorExtension still carries '$field'"
  else
    fail "MessingVectorExtension lost the fppf field '$field'"
  fi
done

# (M3) No instance may upgrade a categorical extension to a Messing extension.
#      The check inspects the *conclusion* of every `instance` header: binder
#      groups `(...)`, `{...}`, `[...]` are stripped first, so an instance that
#      merely takes Messing extensions as arguments (for example the induced
#      kernel map being a homomorphism) is not a violation, while an instance
#      whose result type is a `MessingVectorExtension` is.
if python3 - <<'PYCHECK'
import pathlib, re, sys

violations = []
for f in pathlib.Path("RequestProject").rglob("*.lean"):
    text = f.read_text()
    for m in re.finditer(r"^[ \t]*instance\b", text, re.MULTILINE):
        rest = text[m.end():]
        # header = up to the definition body, at bracket depth zero
        depth, header = 0, []
        i = 0
        while i < len(rest):
            c = rest[i]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            if depth == 0:
                if rest.startswith(":=", i) or rest.startswith("where", i):
                    break
                if c == "\n" and rest[i + 1 : i + 2] not in (" ", "\t"):
                    break
            header.append(c)
            i += 1
        header = "".join(header)
        # strip binder groups, then look at the conclusion
        stripped, depth = [], 0
        for c in header:
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif depth == 0:
                stripped.append(c)
        stripped = "".join(stripped)
        if ":" not in stripped:
            continue
        conclusion = stripped.split(":", 1)[1]
        if "MessingVectorExtension" in conclusion:
            line = text[: m.start()].count("\n") + 1
            violations.append(f"{f}:{line}")

if violations:
    print("  offending instances: " + ", ".join(violations))
    sys.exit(0)   # 0 = "found something", handled by the caller below
sys.exit(1)
PYCHECK
then
  fail "an instance produces a MessingVectorExtension (categorical Epi must not supply fppf exactness)"
else
  ok "no instance silently produces a MessingVectorExtension"
fi

# (M4) The affine Lie must keep its affineness restriction in its statement.
if grep -q 'IsAffine G.carrier' RequestProject/Crystalline/LieGroupScheme.lean; then
  ok "lieOfAffine keeps its [IsAffine] restriction"
else
  fail "the affine Lie construction lost its affineness restriction"
fi

# (M5) The Hom-Witt candidate must not be consumed by the source-facing files.
if grep -qE 'homWittCandidate|HomWittCoefficients' $SRC; then
  fail "the source-facing carrier mentions the Hom-into-Witt candidate"
else
  ok "the source-facing carrier is free of the Hom-into-Witt candidate"
fi

# (M6) The globally free class must not be claimed to be the general notion.
if grep -nE '^(theorem|lemma|instance)[^:]*:[^=]*IsVectorGroupLocally[^=]*→[^=]*IsVectorGroup ' \
     --include='*.lean' -r RequestProject >/dev/null; then
  fail "something proves locally free ⇒ globally free for vector groups"
else
  ok "locally free ⇒ globally free is not claimed"
fi

exit $status
