#!/usr/bin/env bash
# Textual source-fidelity guards for the Dieudonné layer (round M-CRYS 4A).
#
# These complement the Lean guards in
# RequestProject/Audit/DieudonneSourceFidelityGuards.lean.  They fail (exit 1)
# if the quarantine between the `Hom`-into-Witt candidate and the source-facing
# Messing/Vasiu object is broken.
#
# Usage: scripts/check_dieudonne_source_fidelity.sh   (from the project root)

set -u
cd "$(dirname "$0")/.."
status=0

fail() { echo "FAIL: $1"; status=1; }
ok()   { echo "ok:   $1"; }

# (C1) The pre-quarantine names must not reappear.
for name in perfectFieldDieudonneModule DieudonneCrystalExtensionStatement \
            dieudonneModule dieudonneMap DieudonneCoefficients; do
  if grep -rqw "$name" --include='*.lean' RequestProject; then
    fail "quarantined identifier '$name' is back in the Lean sources"
  else
    ok "quarantined identifier '$name' absent"
  fi
done

# (C2) No source-facing file may mention the degenerate coefficient instance.
if grep -q "HomWittCoefficients.trivial" \
     RequestProject/Crystalline/MessingDieudonneCrystal.lean; then
  fail "the source-facing Messing carrier mentions the trivial coefficient object"
else
  ok "the source-facing Messing carrier is free of the trivial coefficient object"
fi

# (C3) Nothing outside the defining file and the guards may touch the Messing
#      carrier, and in particular nothing may construct one.
# (documentation cross-references, written inside backticks, are allowed)
stray=$(grep -rn "MessingDieudonneCrystalData" --include='*.lean' RequestProject \
        | grep -v '`' \
        | grep -v '^RequestProject/Crystalline/MessingDieudonneCrystal.lean' \
        | grep -v '^RequestProject/Audit/DieudonneSourceFidelityGuards.lean')
if [ -n "$stray" ]; then
  fail "MessingDieudonneCrystalData is used outside its file and the guards: $stray"
else
  ok "MessingDieudonneCrystalData is confined to its file and the guards"
fi

if grep -rnE '(def|instance|theorem|lemma|example)[^:]*:[[:space:]]*MessingDieudonneCrystalData' \
     --include='*.lean' RequestProject | grep -v 'Type (u + 1)' >/dev/null; then
  fail "something constructs a MessingDieudonneCrystalData (the existence boundary must stay open)"
else
  ok "no construction of MessingDieudonneCrystalData (existence boundary open)"
fi

# (C4) The candidate/source comparison must remain unproved.
if grep -rnE '^(theorem|lemma|instance)[^:]*(HomWittCandidateIsMessingRealization)' \
     --include='*.lean' RequestProject >/dev/null; then
  fail "the candidate/Messing comparison is claimed as a theorem without a proof review"
else
  ok "the candidate/Messing comparison remains an unproved statement"
fi

# (C5) No Lean file may describe the candidate as Vasiu's Dieudonné crystal.
if grep -rn "the Vasiu Dieudonné crystal" --include='*.lean' RequestProject \
     | grep -v '"is the Vasiu Dieudonné crystal"' >/dev/null; then
  fail "a Lean file calls an object 'the Vasiu Dieudonné crystal'"
else
  ok "no Lean file calls an object 'the Vasiu Dieudonné crystal'"
fi

exit $status
