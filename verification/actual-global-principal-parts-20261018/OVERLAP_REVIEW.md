> Historical focused-check report; see README.md for the final publication scope and current gap boundary.

# Checked original global-section overlap

Source: RequestProject/Vasiu/IdentityDivisorGlobalOverlap.lean
SHA256: 42d7eee9be78badc47cd7a99e2c67d0be478fd29d967da7b21eef0bccc6c554f

identityDivisor_global_section_overlap takes the exact produced local frame
eta, its frame proof, and its already-proved canonical equation i(1)=t^n eta.
For global w it defines c as the actual frame coefficient on U, and defines b
as the actual coefficient on W in the literal canonical frame i_W(1). The
latter frame is constructed by identityDivisor_unit_section_frame_off_identity.
The conclusion retains every literal original restriction map:
  restriction_U(c) = restriction_U(t)^n * restriction_W(b) on U intersect W.

identityDivisor_global_section_overlap_on_chart removes eta, its frame proof,
and canonical normalization as inputs: the existing normalized original
producer constructs them. Its inputs are precisely A with smooth relative
dimension one, original affine charts U,V, U<=hom^-1(V), one^-1(U)=V,
a regular original identity ideal generator t, and n. For the SAME produced
eta it proves the overlap equation for every global w and every open W
disjoint from the actual identity image. It adds no overlap or reciprocity
assumption. An arbitrary global field or Weierstrass model is not needed.

The existing identityPrincipalParts_global_lifting_criterion constructs the
specific W=(hom^-1(V)) intersect complement(image(one)) and proves U union W
covers hom^-1(V). Thus this equation applies to that actual cover. It identifies
the local numerator with an actual regular function off the identity. It is
not itself a global rational-differential construction or a residue-vanishing
theorem.

Verification: final file passed in10.77 seconds with unchanged resource caps;
both exported theorems use only propext,Classical.choice,Quot.sound. The complete
combined stalk+overlap closure is in overlap-check-manifest.json:178 modules,
168 exact published,4 import-only compatibility variants,6 local additions.

## Next necessary global-field interface for the finite-trace route

A direct next geometric target is IsIntegral A.carrier for an arbitrary
field-based smooth connected abelian curve, derived from its existing geometric
hypotheses. The current carrier_connectedSpace_of_field and
carrier_isReduced_of_field do not imply this alone. The actual identity-stalk
DVR theorem supplies local information only. No arbitrary-core irreducibility
endpoint was found in the inspected sources. Do not replace it by the theorem
for an already supplied Weierstrass model.

Once irreducibility is proved, Mathlib.Properties supplies
isIntegral_of_irreducibleSpace_of_isReduced. Mathlib.FunctionField then already
supplies the compatible section/stalk/function-field scalar towers and the
IsFractionRing(stalk x,X.functionField) instance. This is the precise generic
reuse available for transporting the checked local fraction to a global
function field; no new conditional fraction-field scaffold is needed.

Subsequent genuine gaps remain: attach the off-identity regular coefficient
to a global rational differential with the specified local expansion;
extend the existing regular identity parameter to a finite separating map to
P1; prove the differential-trace regularity/local-residue comparison; bridge
the resulting P1 differential to the restricted Aristotle finite Laurent/Cech
residue calculation. No generic global reciprocity theorem was found that
closes these steps directly. See ARISTOTLE_REUSE_ROUTE.md.
