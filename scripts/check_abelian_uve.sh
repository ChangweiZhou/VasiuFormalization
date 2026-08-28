#!/usr/bin/env bash
# Textual guards for the abelian-scheme universal vector extension
# (round M-CRYS 6B: intrinsic universal vector extension, dual data
# quarantined).
#
# These complement the machine-checked guards in
#   RequestProject/Audit/AbelianUVEGuards.lean
#   RequestProject/Audit/AbelianUVEIntrinsicGuards.lean
#   RequestProject/Audit/AbelianUVEHostileTest.lean
# They fail (exit 1) if the discipline of the round is broken.
#
# Usage: scripts/check_abelian_uve.sh   (from the project root)

set -u
cd "$(dirname "$0")/.."
status=0

fail() { echo "FAIL: $1"; status=1; }
ok()   { echo "ok:   $1"; }

SRC="RequestProject/Crystalline/AbelianUniversalVectorExtension.lean"
QUAR="RequestProject/Crystalline/DualAbelianQuarantine.lean"

# (A1) No affineness hypothesis may occur in the universal-extension layer.
if grep -n 'IsAffine' "$SRC" | grep -v '^\s*--' | grep -v 'not an affine' \
     | grep -v 'no affine' >/dev/null; then
  fail "the universal-extension layer mentions IsAffine"
else
  ok "no IsAffine hypothesis in the universal-extension layer"
fi

# (A2) No arbitrary vector-group class parameter may return.
if grep -nw 'Vec' "$SRC" | grep -v '`Vec`' >/dev/null; then
  fail "an arbitrary vector-group class parameter is back"
else
  ok "no arbitrary vector-group class parameter"
fi

# (A3) The source-facing layer may not mention any dual-abelian-scheme datum.
# (Prose mentions inside docstrings are written in backticks and are ignored;
#  the machine-checked guards check the elaborated declarations themselves.)
if grep -n 'DualAbelianSchemeDatum\|DualAbelianSchemeCandidateDatum\|HasCanonicalVectorKernel\|HasCandidateVectorKernel' "$SRC" \
     | grep -v '`' | grep -v '^\s*[0-9]*:\s*--' >/dev/null; then
  fail "the source-facing universal-extension layer mentions a dual-abelian-scheme datum"
else
  ok "the source-facing universal-extension layer mentions no dual-abelian-scheme datum"
fi

# (A4) The source-facing existence statement is intrinsic in A.
if grep -A2 'def AbelianSchemeUniversalVectorExtensionExists' "$SRC" \
     | grep -q 'AbelianSchemeMessingCarrierExistsStatement A'; then
  ok "the existence boundary is the intrinsic Messing carrier boundary"
else
  fail "the existence boundary is no longer the intrinsic Messing carrier boundary"
fi

if grep -A2 'def AbelianSchemeUniversalVectorExtensionExists' "$SRC" | grep -q 'D :'; then
  fail "the existence boundary takes a dual-datum argument"
else
  ok "the existence boundary takes no dual-datum argument"
fi

# (A5) Base change must be isolated, not folded into existence.
if grep -A3 'def AbelianSchemeUniversalVectorExtensionExists' "$SRC" \
     | grep -q 'BaseChange'; then
  fail "base change has been folded into the existence boundary"
else
  ok "base change is isolated from existence"
fi

# (A6) The quarantined candidate datum and the comparison-only target exist.
if grep -q 'structure DualAbelianSchemeCandidateDatum' "$QUAR" \
   && grep -q 'def UniversalVectorKernelOmegaDualComparison' "$QUAR"; then
  ok "the candidate dual datum is quarantined and the duality comparison is separate"
else
  fail "the quarantine layer or the duality comparison target is missing"
fi

# (A7) No sorry / axiom / native_decide in the round-6B files.
for f in "$SRC" "$QUAR" \
         RequestProject/Audit/AbelianUVEGuards.lean \
         RequestProject/Audit/AbelianUVEIntrinsicGuards.lean \
         RequestProject/Audit/AbelianUVEHostileTest.lean; do
  if grep -nE '(^|[^A-Za-z])(sorry|admit|native_decide)([^A-Za-z]|$)' "$f" >/dev/null \
     || grep -nE '^axiom ' "$f" >/dev/null; then
    fail "$f contains sorry/admit/axiom/native_decide"
  else
    ok "$f is free of sorry/admit/axiom/native_decide"
  fi
done

exit $status
