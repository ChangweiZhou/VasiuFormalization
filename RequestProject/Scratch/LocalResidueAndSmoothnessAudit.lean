import Mathlib

/-!
# Local residue fields and formal smoothness API audit

This scratch module records the exact pinned APIs relevant to the repair of
Proposition `prop:completed-local` in `Vasiu_integral_models_streamlined.tex`.
It deliberately makes no theorem connecting completion to smoothness of an
original finite-type local algebra, because no such theorem was found.
-/

#check IsLocalHom
#check IsLocalRing.ResidueField
#check IsLocalRing.residue
#check IsLocalRing.ResidueField.map
#check IsLocalRing.ResidueField.map_comp_residue
#check Function.Surjective
#check Algebra.FormallySmooth
#check Algebra.FormallySmooth.lift
#check Algebra.FormallySmooth.of_equiv
#check Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq
#check Algebra.EssFiniteType
#check IsAdicComplete
#check AdicCompletion
#check AdicCompletion.ofAlgEquiv
#check MvPowerSeries
#check PowerSeries
#check (inferInstance : ∀ {k : Type} [Field k], IsLocalRing (PowerSeries k))

/-- **Regression typecheck for the residue-field map in equation (6.4),
Proposition `prop:completed-local`.**

For a local algebra homomorphism `theta`, the exact induced map is
`IsLocalRing.ResidueField.map theta.toRingHom`. -/
noncomputable example
    {O R S : Type*} [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S] [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) [IsLocalHom theta.toRingHom] :
    IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField S :=
  IsLocalRing.ResidueField.map theta.toRingHom

/-- **Pinned power-series local-ring instance relevant to equation (6.4),
Proposition `prop:completed-local`.** -/
example : IsLocalRing (PowerSeries ℚ) := inferInstance
