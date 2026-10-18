> Historical focused-check report; see README.md for the final publication scope and current gap boundary.

# Checked actual identity-stalk rational residue specialization

Full declarations and proofs:
RequestProject/Vasiu/AbelianIdentityGlobalPrincipalPartRationalResidue.lean
SHA256: 6355b4819e767d09e64f8b33b0ff6a23b40a4693d80c710234d0ea8cafddbfc6

The final exported declaration is
VasiuICM.AbelianSchemeCore.exists_identity_global_principal_part_rational_residue.
Its inputs are only a field K, A : AbelianSchemeCore(Spec K),
SmoothOfRelativeDimension 1 A.hom, and a base point s. There are no supplied
chart, frame, augmentation, domain, differential factor, global vanishing,
residue-zero lifting, or Weierstrass-presentation assumptions.

The theorem constructs one actual original chart and regular parameter;
the actual identity-stalk domain from the existing geometric theorem;
the split augmentation agreeing with the literal germ map; the actual global
Kaehler frame omega and its literal Taylor differential coefficient g, proved
a unit; and for each positive length n+1, the normalized positive-divisor
frame eta and the original principal-parts pushforward equivalence E.

For every w in Gamma(A.identityDivisorModule(n+1),top), its original projected
principal part has weighted residue equal to the Laurent residue of the image
of germ(c)/germ(t)^(n+1) in the fraction field of the ACTUAL identity stalk,
multiplied by the actual coefficient g. Here c is the coefficient of the
literal restriction of w in the SAME eta, and the canonical equation
unitToIdentityDivisor(n+1)(1)=t^(n+1) eta remains exported.

Precision: omega is exported as a global Kaehler frame with a constructed
Taylor factor. No separate translation-invariance certificate is exported.
The theorem does not glue a global rational differential, construct a finite
map to P1, or prove global residue vanishing or the residue-zero lifting converse.

The on-chart helper accepts explicit augmentation/germ data; the final
existential theorem constructs and discharges every one of those inputs.
Factoring this helper removed a cumulative elaboration-heartbeat failure.
No resource limits were increased. The final source passed in 21.32 seconds
at one thread,6500MB,180-second cap,200000 heartbeats and20000 synthesis
heartbeats. Both theorem axiom reports contain only propext,Classical.choice,
Quot.sound. Earlier failed diagnostics are retained and listed in the manifest.

stalk-check-manifest.json verifies all175 source hashes and accepted receipts:
166 exact published sources,4 explicit-import compatibility variants and5
local additions. The four variants change imports only; this is a checked
compatibility closure, not a build of the unmodified remote umbrella imports.
The source hashes, printed axioms and full receipt closure received independent
read-only review. Nothing has been published.

## Next smallest concrete global prerequisite

Existing IdentityDivisorOffIdentityFrame proves that the literal canonical
unit section is a frame on the original identity complement W. Existing
IdentityPrincipalPartsGlobalLiftingCriterion constructs W and the actual
U union W cover. Thus the off-identity regular coefficient b of global w is
already obtainable from the existing frame equivalence.

The next small compatibility equation is
  c restricted to U intersect W = t^(n+1) restricted there * b restricted there.
It follows from actual restriction naturality and the retained canonical frame
equation. This identifies the local rational germ with a function regular away
from the identity, without assuming global integrality or a Weierstrass model.

For the later finite-trace route, global carrier integrality remains a separate
interface to construct. Once available, pinned Mathlib FunctionField.lean
already supplies IsFractionRing(stalk x,X.functionField) and the compatible
section/stalk scalar tower. No need to recreate that generic fraction-field
comparison. See ARISTOTLE_REUSE_ROUTE.md for the restricted P1 reuse and the
still-missing differential trace and finite morphism proofs.
