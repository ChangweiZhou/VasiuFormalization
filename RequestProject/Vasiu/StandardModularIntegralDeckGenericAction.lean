import RequestProject.Vasiu.StandardModularIntegralDeckAction
import RequestProject.Vasiu.StandardModularIntegralAdjointGenericFibre
import RequestProject.Concrete.AffineFiniteGroupQuotient

/-!
# Residual deck equivariance of the actual generic comparison

The residual group is the explicit order-two deck group. Its actual action
commutes with coordinate localization, and the checked cartesian comparison
therefore intertwines its integral base change with its generic action. The
fixed-ring projection is invariant under this same action.

These are the maps needed for the K(3) to H₀⁺ residual quotient. The separate
identification with the actual adelic quotient H₀⁺/K(3), and the production
reflex-prime base transport, are not supplied by a type label here. Elements
outside the appropriate normalizer still require changing finite levels.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralDeckBaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open StandardModularIntegralLevelThree StandardModularIntegralAdjointQuotient
open StandardModularIntegralDeckQuotient StandardModularIntegralAdjointBaseChange

attribute [local instance] StandardModularIntegralDeckQuotient.affineSelfDistribMulAction

variable (R : Type) [CommRing R]

/-- The actual action of the residual order-two group on the cover over its base. -/
def residualSpecAction : FiniteLevel.HeckeAction DeckGroup (coverStructure R) :=
  FiniteGroupQuotient.specAction R (CoordinateRing R) DeckGroup

@[simp] theorem residualSpecAction_toHom (g : DeckGroup) :
    (residualSpecAction R g).toHom = Spec.map (CommRingCat.ofHom
      ((MulSemiringAction.toAlgEquiv R (CoordinateRing R) g⁻¹).toRingHom)) := rfl

/-- The actual fixed-ring projection coequalizes the residual deck action. -/
theorem quotientProjection_residual_invariant (g : DeckGroup) :
    (residualSpecAction R g).toHom ≫ quotientProjection R = quotientProjection R := by
  rw [residualSpecAction_toHom, quotientProjection, ← Spec.map_comp]
  congr 1
  ext a
  change g⁻¹ • (a : CoordinateRing R) = (a : CoordinateRing R)
  have ha : (a : CoordinateRing R) ∈
      FiniteGroupQuotient.invariantSubalgebra R (CoordinateRing R) DeckGroup := by
    rw [invariantSubalgebra_eq_adjoint]
    exact a.property
  exact FiniteGroupQuotient.mem_invariantSubalgebra.mp ha g⁻¹

variable (K : Type) [CommRing K] [Algebra R K]

/-- The actual coordinate localization intertwines the residual scheme actions. -/
theorem residualSpecAction_localization (g : DeckGroup) :
    (residualSpecAction K g).toHom ≫ coverMap R K =
      coverMap R K ≫ (residualSpecAction R g).toHom := by
  simp only [residualSpecAction_toHom, coverMap,
    ← Spec.map_comp]
  congr 1
  ext a
  exact (coordMap_deck_smul R K g⁻¹ a).symm

/-- The actual base change of one residual deck automorphism. -/
def baseChangedResidualHom (g : DeckGroup) :
    pullback (coverStructure R) (baseMap R K) ⟶
      pullback (coverStructure R) (baseMap R K) :=
  pullback.map _ _ _ _ (residualSpecAction R g).toHom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using!
      (FiniteLevel.AutOver.toHom_over (residualSpecAction R g)).symm)
    (by simp)

/-- The actual generic-fibre comparison is equivariant for the residual group. -/
theorem coverGenericFibreIso_residual_equivariant
    (M : Submonoid R) [IsLocalization M K] (g : DeckGroup) :
    baseChangedResidualHom R K g ≫ (coverGenericFibreIso R K M).hom =
      (coverGenericFibreIso R K M).hom ≫ (residualSpecAction K g).toHom := by
  apply (cancel_mono (coverGenericFibreIso R K M).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · simp only [baseChangedResidualHom, pullback.map, pullback.lift_fst,
      Category.assoc, coverGenericFibreIso, Iso.symm_inv,
      IsPullback.isoPullback_hom_fst]
    rw [residualSpecAction_localization, ← Category.assoc]
    exact congrArg (fun f => f ≫ (residualSpecAction R g).toHom)
      (cover_isPullback R K M).isoPullback_inv_fst.symm
  · simp only [baseChangedResidualHom, pullback.map, pullback.lift_snd,
      Category.comp_id, Category.assoc, coverGenericFibreIso, Iso.symm_inv,
      IsPullback.isoPullback_hom_snd]
    rw [FiniteLevel.AutOver.toHom_over]
    exact (cover_isPullback R K M).isoPullback_inv_snd.symm

end VasiuICM.StandardModularIntegralDeckBaseChange

#print axioms VasiuICM.StandardModularIntegralDeckBaseChange.quotientProjection_residual_invariant
#print axioms VasiuICM.StandardModularIntegralDeckBaseChange.residualSpecAction_localization
#print axioms VasiuICM.StandardModularIntegralDeckBaseChange.coverGenericFibreIso_residual_equivariant
