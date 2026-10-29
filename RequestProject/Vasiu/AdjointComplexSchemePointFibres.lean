import RequestProject.Vasiu.AdjointComplexDeckQuotient
import Mathlib.Algebra.Algebra.Hom.Rat

/-! Native Spec-valued complex-point translation of the proved invariant
restriction and deck fibres. This remains algebraic, not PGL2 uniformization. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularAdjointGenericObject
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution
local instance nativeSchemeAffineSelfModule : Module AffineRing AffineRing := Semiring.toModule
local instance nativeSchemeAffineSelfDistribMulAction : DistribMulAction AffineRing AffineRing :=
  nativeSchemeAffineSelfModule.toDistribMulAction

def rationalAffineComplexPointEquiv (B : Type) [CommRing B] [Algebra ℚ B] :
    (B →ₐ[ℚ] ℂ) ≃ (Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of B)) where
  toFun h := Spec.map (CommRingCat.ofHom h.toRingHom)
  invFun x := (Spec.preimage x).hom.toRatAlgHom
  left_inv h := by
    apply AlgHom.ext
    intro b
    change (Spec.preimage (Spec.map (CommRingCat.ofHom h.toRingHom))).hom b = h b
    rw [Spec.preimage_map]
    rfl
  right_inv x := Spec.map_preimage x

def adjointComplexSchemePointMap
    (x : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of CoordinateRing)) :
    Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of adjointSubalgebra) :=
  x ≫ Spec.map coverRingHom

theorem adjointComplexSchemePointMap_spec (h : CoordinateRing →ₐ[ℚ] ℂ) :
    adjointComplexSchemePointMap (rationalAffineComplexPointEquiv CoordinateRing h) =
      rationalAffineComplexPointEquiv adjointSubalgebra (complexPointRestriction h) := by
  change Spec.map (CommRingCat.ofHom h.toRingHom) ≫ Spec.map coverRingHom = _
  rw [← Spec.map_comp]
  rfl

theorem complexPointSpec_deck (h : CoordinateRing →ₐ[ℚ] ℂ) :
    rationalAffineComplexPointEquiv CoordinateRing (h.comp sigmaAlg) =
      rationalAffineComplexPointEquiv CoordinateRing h ≫ deckSchemeAut := by
  change Spec.map (CommRingCat.ofHom (h.comp sigmaAlg).toRingHom) =
    Spec.map (CommRingCat.ofHom h.toRingHom) ≫ Spec.map (CommRingCat.ofHom sigmaRingHom)
  rw [← Spec.map_comp]
  rfl

theorem adjointComplexSchemePointMap_surjective : Function.Surjective adjointComplexSchemePointMap := by
  intro x
  obtain ⟨h,hh⟩ := complexPointRestriction_surjective ((rationalAffineComplexPointEquiv adjointSubalgebra).symm x)
  refine ⟨rationalAffineComplexPointEquiv CoordinateRing h,?_⟩
  rw [adjointComplexSchemePointMap_spec,hh]
  exact (rationalAffineComplexPointEquiv adjointSubalgebra).apply_symm_apply x

theorem adjointComplexSchemePointMap_eq_iff_deck
    (x y : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of CoordinateRing)) :
    adjointComplexSchemePointMap x = adjointComplexSchemePointMap y ↔
      x=y ∨ x=y≫deckSchemeAut := by
  obtain ⟨h,rfl⟩ := (rationalAffineComplexPointEquiv CoordinateRing).surjective x
  obtain ⟨g,rfl⟩ := (rationalAffineComplexPointEquiv CoordinateRing).surjective y
  rw [adjointComplexSchemePointMap_spec,adjointComplexSchemePointMap_spec,
    (rationalAffineComplexPointEquiv adjointSubalgebra).injective.eq_iff,
    complexPointRestriction_eq_iff_deck,← complexPointSpec_deck,
    (rationalAffineComplexPointEquiv CoordinateRing).injective.eq_iff,
    (rationalAffineComplexPointEquiv CoordinateRing).injective.eq_iff]

end VasiuICM.StandardModularAdjointGenericObject
#print axioms VasiuICM.StandardModularAdjointGenericObject.rationalAffineComplexPointEquiv
#print axioms VasiuICM.StandardModularAdjointGenericObject.adjointComplexSchemePointMap_surjective
#print axioms VasiuICM.StandardModularAdjointGenericObject.adjointComplexSchemePointMap_eq_iff_deck
