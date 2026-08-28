import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Complete-local tangent surjectivity

This file isolates the corrected standard complete-local algebra input used in
Proposition `prop:completed-local` of `Vasiu_integral_models_streamlined.tex`.
The source has the same closed-point residue field on both sides of (6.4), as
well as surjectivity on cotangent spaces.  Both conditions are explicit here.
-/

universe uO uR uS

namespace VasiuICM

/-- **Complete-local hypotheses in Proposition `prop:completed-local`.**

The source and target of (6.4) are local rings, complete for their maximal-ideal
adic topologies, and (6.4) is a local homomorphism. -/
structure CompleteLocalRingHypotheses
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) : Prop where
  source_complete : IsAdicComplete (IsLocalRing.maximalIdeal R) R
  target_complete : IsAdicComplete (IsLocalRing.maximalIdeal S) S
  local_map : IsLocalHom theta.toRingHom

/-- **Residue-field compatibility implicit in equation (6.4), Proposition
`prop:completed-local`.**

This is surjectivity of the actual map on residue fields induced by the local
homomorphism `theta`.  In the source, both closed points have the same residue
field and this induced map is the identity. -/
noncomputable def ResidueFieldMapSurjective
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (h : IsLocalHom theta.toRingHom) : Prop :=
  letI : IsLocalHom theta.toRingHom := h
  Function.Surjective (IsLocalRing.ResidueField.map theta.toRingHom)

/-- **Cotangent surjectivity corresponding to Lemma `lem:tangent`.**

This is the concrete maximal-ideal-modulo-square formulation needed by the
Cohen/Nakayama argument: every element of the target maximal ideal is congruent
modulo its square to the image of an element of the source maximal ideal. -/
def CotangentMapSurjective
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) : Prop :=
  ∀ y : S, y ∈ IsLocalRing.maximalIdeal S →
    ∃ x : R, x ∈ IsLocalRing.maximalIdeal R ∧
      theta x - y ∈ (IsLocalRing.maximalIdeal S) ^ 2

/-- **Corrected standard Cohen/Nakayama input in Proposition
`prop:completed-local`.**

For a local map of complete Noetherian local rings, surjectivity on the residue
field and on cotangent spaces implies surjectivity of the ring map.  The
residue-field hypothesis is essential: a proper field extension has zero
cotangent spaces but need not be surjective.  This package contains no
injectivity, dimension, equivalence, or formal-smoothness conclusion. -/
structure CompleteLocalTangentSurjectivityPackage : Prop where
  surjective :
    ∀ {O : Type uO} {R : Type uR} {S : Type uS}
      [CommRing O] [CommRing R] [CommRing S]
      [Algebra O R] [Algebra O S]
      [IsLocalRing R] [IsLocalRing S]
      [IsNoetherianRing R] [IsNoetherianRing S]
      (theta : R →ₐ[O] S)
      (H : CompleteLocalRingHypotheses theta),
      @ResidueFieldMapSurjective O R S _ _ _ _ _ _ _ theta H.local_map →
      CotangentMapSurjective theta →
      Function.Surjective theta

end VasiuICM
