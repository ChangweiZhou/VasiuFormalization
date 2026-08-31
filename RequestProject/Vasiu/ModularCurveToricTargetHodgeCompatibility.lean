import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.SplitTorusBaseChange
import RequestProject.Vasiu.ModularCurveToricTarget

/-!
# Typed real Hodge compatibility for the modular toric target

This module identifies the real base change of the represented rational
`GL₂ × Gₘ` target with its explicit real model.  It then proves that the
actual target projections commute with the actual Deligne morphisms.  These
are typed coordinate-algebra diagrams, not heterogeneous equality tags.
-/

namespace VasiuICM
namespace ModularCurveToricTargetHodgeCompatibility

noncomputable local instance rationalGL2HopfForTargetHodge :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

/-- A rational represented map together with its real realization and the
commutative Deligne-morphism square. -/
structure HodgeMapRealization {G₁ G₂ : AffineGroupHopf ℚ}
    (f : AffineGroupHopf.Hom G₁ G₂)
    (R₁ R₂ : AffineGroupHopf ℝ)
    (h₁ : AffineGroupHopf.Hom DeligneTorus.affineGroup R₁)
    (h₂ : AffineGroupHopf.Hom DeligneTorus.affineGroup R₂) where
  sourceCoordEquiv : (G₁.baseChange ℝ).Coord ≃ₐc[ℝ] R₁.Coord
  targetCoordEquiv : (G₂.baseChange ℝ).Coord ≃ₐc[ℝ] R₂.Coord
  realMap : AffineGroupHopf.Hom R₁ R₂
  realMap_commutes : AffineGroupHopf.Hom.comp realMap h₁ = h₂
  baseChange_compatible : ∀ x : (G₂.baseChange ℝ).Coord,
    sourceCoordEquiv ((f.baseChange ℝ) x) =
      realMap (targetCoordEquiv x)

/-- Base change commutes with the represented direct product in the exact
form needed for the modular toric target. -/
noncomputable def targetRealBaseChangeCoordEquiv :
    (ModularCurveToricTarget.group.baseChange ℝ).Coord ≃ₐc[ℝ]
      ModularCurveToricTarget.realGroup.Coord :=
  (tensorBaseChangeBialgEquiv ℚ ℝ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ)
    (LaurentPolynomial ℚ)).trans
    (tensorBialgEquivCongr
      (BialgEquiv.refl ℝ ModularCurveShimura.realBaseChange.Coord)
      (multiplicativeGroupBaseChangeEquiv ℚ ℝ))

/-- The group morphism represented contravariantly by the preceding
coordinate equivalence. -/
noncomputable def targetRealComparison :
    AffineGroupHopf.Hom ModularCurveToricTarget.realGroup
      (ModularCurveToricTarget.group.baseChange ℝ) :=
  targetRealBaseChangeCoordEquiv.toBialgHom

/-- The actual target Deligne morphism transported to the literal real base
change of the rational target. -/
noncomputable def targetHodgeBaseChange :
    AffineGroupHopf.Hom DeligneTorus.affineGroup
      (ModularCurveToricTarget.group.baseChange ℝ) :=
  AffineGroupHopf.Hom.comp targetRealComparison ModularCurveToricTarget.h

/-- The real comparison intertwines the base-changed rational projection and
the explicit real first projection. -/
theorem targetRealComparison_toCover :
    AffineGroupHopf.Hom.comp
        (ModularCurveToricTarget.toCover.baseChange ℝ)
        targetRealComparison =
      AffineGroupHopf.directProductFst ModularCurveShimura.realBaseChange
        (AffineGroupHopf.multiplicativeGroup ℝ) := by
  apply AffineGroupHopf.Hom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
      change targetRealBaseChangeCoordEquiv
          ((ModularCurveToricTarget.toCover.baseChange ℝ) (r ⊗ₜ[ℚ] a)) =
        (r ⊗ₜ[ℚ] a) ⊗ₜ[ℝ]
          (1 : (AffineGroupHopf.multiplicativeGroup ℝ).Coord)
      rw [AffineGroupHopf.Hom.baseChange_tmul]
      change targetRealBaseChangeCoordEquiv
          (r ⊗ₜ[ℚ] (a ⊗ₜ[ℚ]
            (1 : (AffineGroupHopf.multiplicativeGroup ℚ).Coord))) =
        (r ⊗ₜ[ℚ] a) ⊗ₜ[ℝ]
          (1 : (AffineGroupHopf.multiplicativeGroup ℝ).Coord)
      change tensorBialgEquivCongr
          (BialgEquiv.refl ℝ ModularCurveShimura.realBaseChange.Coord)
          (multiplicativeGroupBaseChangeEquiv ℚ ℝ)
          (tensorBaseChangeBialgEquiv ℚ ℝ
            (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ)
            (LaurentPolynomial ℚ)
            (r ⊗ₜ[ℚ] (a ⊗ₜ[ℚ]
              (1 : (AffineGroupHopf.multiplicativeGroup ℚ).Coord)))) =
        (r ⊗ₜ[ℚ] a) ⊗ₜ[ℝ]
          (1 : (AffineGroupHopf.multiplicativeGroup ℝ).Coord)
      rw [tensorBaseChangeBialgEquiv_tmul, tensorBialgEquivCongr_tmul]
      rw [← Algebra.TensorProduct.one_def, map_one]
      rfl
  | add x y hx hy =>
      rw [map_add, map_add, hx, hy]

/-- The transported target Hodge morphism projects to the actual modular
cover Hodge morphism. -/
theorem targetToCover_hodgeCompatible :
    AffineGroupHopf.Hom.comp
        (ModularCurveToricTarget.toCover.baseChange ℝ)
        targetHodgeBaseChange = ModularCurveShimura.h := by
  rw [targetHodgeBaseChange]
  rw [← AffineGroupHopf.Hom.comp_assoc, targetRealComparison_toCover]
  exact ModularCurveToricTarget.h_projects_to_modular_h

/-- The same real comparison intertwines the rational target-to-adjoint map
with the explicit real composite. -/
theorem targetRealComparison_toAdjoint :
    AffineGroupHopf.Hom.comp
        (ModularCurveToricTarget.toAdjoint.baseChange ℝ)
        targetRealComparison =
      AffineGroupHopf.Hom.comp
        (GL2Adjoint.adjointQuotient.baseChange ℝ)
        (AffineGroupHopf.directProductFst ModularCurveShimura.realBaseChange
          (AffineGroupHopf.multiplicativeGroup ℝ)) := by
  rw [ModularCurveToricTarget.toAdjoint]
  rw [AffineGroupHopf.Hom.comp_baseChange]
  rw [AffineGroupHopf.Hom.comp_assoc]
  rw [targetRealComparison_toCover]

/-- The transported target Hodge morphism maps to the actual modular adjoint
Hodge morphism. -/
theorem targetToAdjoint_hodgeCompatible :
    AffineGroupHopf.Hom.comp
        (ModularCurveToricTarget.toAdjoint.baseChange ℝ)
        targetHodgeBaseChange = ModularCurveShimura.adjointH := by
  rw [ModularCurveToricTarget.toAdjoint]
  rw [AffineGroupHopf.Hom.comp_baseChange]
  rw [AffineGroupHopf.Hom.comp_assoc]
  rw [targetToCover_hodgeCompatible]
  exact ModularCurveShimura.adjointH_factorization.symm

end ModularCurveToricTargetHodgeCompatibility
end VasiuICM
