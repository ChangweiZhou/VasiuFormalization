# M1269 — literal affine-preimage restriction localization

For finite g:D→T, affine V⊂T and r∈Γ(T,V), the actual section ring
Γ(D,g⁻¹D(r)) is localization of Γ(D,g⁻¹V) away from g.app V r,
under the algebra defined by the literal presheaf restriction.
The second certificate is the actual g.app naturality square with both
native restriction edges, and does not require finiteness.

Finite g is used only to produce the affine preimage of V. No flatness,
LFP, Noetherianity, regular-pair, chart-isomorphism or extension premise.
Proofs apply Scheme.preimage_basicOpen, IsAffineOpen.preimage,
isLocalization_of_eq_basicOpen and Hom.naturality directly.
One named module plus independent exact-type/standard-axiom consumer passed
at unchanged caps on first attempts. No metadata exclusions or failed runs.
STOP before base-chart identification, overlap e, Cech-to-E, H0 or Hopf.
