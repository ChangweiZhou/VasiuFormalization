> Historical focused-check report; see README.md for the final publication scope and current gap boundary.

# Exact original global-section specialization

Repository: ChangweiZhou/VasiuFormalization
Branch: claude/vigilant-feynman-rglq6l
Published base: 60e6ff9e644d32529238742c2de31882fdb11022

The full exported theorem declarations, including universe, instance and
explicit hypotheses, are in RequestProject/Vasiu/IdentityChartGlobalPrincipalParts.lean.
Verification PASSED on the isolated import-only compatibility closure. All
145 modules have source-matched accepted receipts; the four import-only
changes preserve every published declaration/proof. Both exported theorem
axiom reports contain only propext, Classical.choice and Quot.sound. This is
not a build of the unmodified remote umbrella imports. Full receipts and
source provenance are recorded in specific-check-manifest.json.

## Inputs

Both declarations take the existing AbelianSchemeCore A over an arbitrary
scheme S, original affine opens U of A.carrier and V of S, U <= hom^-1(V),
one^-1(U)=V, an original regular section t on U, the equality of the
original identity ideal on U with (t), and a natural number n.
No supplied divisor frame, residue-vanishing hypothesis, duality hypothesis,
field assumption, or extra geometric assumption is added.

## Constructed output

identity_principal_parts_normalized_pushforward_quotient_on_chart retains
eta = dualFrame(regularEquationSection(t^n)) from the existing producer.
It exports the actual equation unitToIdentityDivisor(n)_U(1)=t^n eta,
together with the SAME quotient equivalence E and its representative identity.
The proof is an additive strengthening of the published proof; the original
producer source and API are unchanged.

identity_global_section_principal_parts_on_chart retains this normalized
frame and E. For EVERY w in Gamma(A.identityDivisorModule n, top), it proves
that E applied to the original principal-parts projection of w restricted
to hom^-1(V) is exactly the quotient class of the frame coefficient of the
literal restriction of w to U. Restriction injectivity is constructed from
identityPrincipalParts_restriction_bijective. The representative identity is
constructed by the normalized producer. Sheaf naturality supplies the
remaining compatibility, without replacing the original maps.

## Exact use in the residue gap

At n+1 over a field, applying the already-constructed weighted residue
functional to this equality identifies the original global-section principal
part with its actual local coefficient. The checked generic
ModuleGlobalPrincipalPartResidue theorem compares that coefficient with the
Laurent residue of its rational stalk germ. The newly exported canonical
frame equation removes the otherwise hidden unit-normalization ambiguity.

This is the interface needed BEFORE global reciprocity: it identifies which
rational local germ the original global section produces. It does not prove
that these local germs glue to the required global rational differential,
that its other residues vanish, or that the global residue sum vanishes.
Those geometric/global steps still require construction. The residue-zero
lifting converse also remains separate.

The pinned Mathlib's ring-element trace/localization and rational-function
algebra are reusable, but no applicable differential residue/trace comparison
or algebraic projective-line global residue theorem was found. A finite-map
reduction therefore requires new proofs of those statements and the relevant
finite-map construction; it is not an existing theorem application. No new
axiom is proposed to bypass them. See GLOBAL_SECTION_REVIEW.md for the
imperfect-field boundary.

## Subsequent checked actual-stalk milestone

The actual identity-stalk rational-residue specialization is now checked in
AbelianIdentityGlobalPrincipalPartRationalResidue.lean. See ACTUAL_STALK_REVIEW.md
and stalk-check-manifest.json for its exact constructed data, full175-module
receipt closure, and remaining global-geometry boundary. Earlier statements
about that specialization being open describe the previous milestone only.
