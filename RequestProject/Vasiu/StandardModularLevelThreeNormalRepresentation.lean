import RequestProject.Vasiu.StandardModularLevelThreeCoordinatePoints
import RequestProject.Vasiu.StandardModularLevelThreeNormalParameters
import RequestProject.Vasiu.StandardModularLevelThreeNormalParameterMap

/-!
# The actual coordinate ring represents nondegenerate normal parameters

This constructs the two inverse maps, and their naturality, rather than
assuming a comparison of represented functors. The objects are normalized
Weierstrass coefficients and their marked coordinate. Arbitrary elliptic-family
presentations and descent remain a separate geometric obligation.
-/

noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open StandardModularLevelThreeNormalInverse

variable (R : Type) [CommRing R]
variable {T : Type*} [CommRing T] [Algebra R T]

/-- The inverse normal coordinates give an actual point of the original presentation. -/
def coordinatePointOfNormalParameters (p : Parameters T) : CoordinatePoint T where
  b := p.originalB
  c := p.originalC
  relation := p.original_level_relation
  denominator_isUnit := p.original_denominator_isUnit

/-- The classifying algebra map constructed from the inverse coordinates. -/
def normalParameterEval (p : Parameters T) : CoordinateRing R →ₐ[R] T :=
  coordinatePointEval R (coordinatePointOfNormalParameters p)

@[simp] theorem normalParameterEval_bCoord (p : Parameters T) :
    normalParameterEval R p (bCoord R) = p.originalB :=
  coordinatePointEval_bCoord R _

@[simp] theorem normalParameterEval_cCoord (p : Parameters T) :
    normalParameterEval R p (cCoord R) = p.originalC :=
  coordinatePointEval_cCoord R _

/-- Extract normalized parameters from an actual algebra-valued point. -/
def normalParameterOfAlgHom (f : CoordinateRing R →ₐ[R] T) : Parameters T :=
  (normalParameters R).map f.toRingHom

/-- The normalization unit evaluated at the inverse coordinates is the inverse's unit. -/
theorem normalParameterEval_unit (p : Parameters T) :
    Units.map (normalParameterEval R p).toRingHom (normalizingUnit R) = p.scalingUnit := by
  apply Units.ext
  apply p.originalC_isUnit.mul_right_cancel
  change normalParameterEval R p (normalizingUnit R) * p.originalC = _
  rw [← normalParameterEval_cCoord R p, ← map_mul, normalizingUnit_mul_c,
    map_add, normalParameterEval_bCoord, normalParameterEval_cCoord,
    p.scalingUnit_mul_originalC]

theorem normalParameterEval_inv_unit (p : Parameters T) :
    normalParameterEval R p (↑((normalizingUnit R)⁻¹) : CoordinateRing R) =
      (↑(p.scalingUnit⁻¹) : T) := by
  exact congrArg (fun u : Tˣ => (↑(u⁻¹) : T)) (normalParameterEval_unit R p)

@[simp] theorem normalParameterEval_a1 (p : Parameters T) :
    normalParameterEval R p (normalCurve R).a₁ = p.a := by
  rw [normalCurve_a₁, map_mul, normalParameterEval_inv_unit,
    map_sub, map_mul, map_ofNat, normalParameterEval_cCoord, map_one]
  exact p.normalize_original_a1

@[simp] theorem normalParameterEval_a3 (p : Parameters T) :
    normalParameterEval R p (normalCurve R).a₃ = p.b := by
  rw [normalCurve_a₃, map_mul, map_pow, normalParameterEval_inv_unit, a3Coord_formula]
  simp only [map_sub, map_mul, map_neg, map_ofNat, map_pow,
    normalParameterEval_bCoord, normalParameterEval_cCoord]
  exact p.normalize_original_a3

@[simp] theorem normalParameterEval_d (p : Parameters T) :
    normalParameterEval R p (normalSecondCoord R) = p.d := by
  rw [normalSecondCoord, map_mul, map_pow, normalParameterEval_inv_unit,
    normalParameterEval_cCoord]
  exact p.normalize_originalC

/-- Evaluation followed by normalization recovers every normalized parameter. -/
theorem normalParameterOfAlgHom_eval (p : Parameters T) :
    normalParameterOfAlgHom R (normalParameterEval R p) = p := by
  apply Parameters.ext
  · exact normalParameterEval_a1 R p
  · exact normalParameterEval_a3 R p
  · exact normalParameterEval_d R p

/-- Normalization followed by evaluation recovers the original algebra map. -/
theorem normalParameterEval_ofAlgHom (f : CoordinateRing R →ₐ[R] T) :
    normalParameterEval R (normalParameterOfAlgHom R f) = f := by
  apply coordinateAlgHom_ext R
  · rw [normalParameterEval_bCoord]
    change ((normalParameters R).map f.toRingHom).originalB = f (bCoord R)
    rw [← Parameters.map_originalB, (normalParameters_inverse R).2.2]
    rfl
  · rw [normalParameterEval_cCoord]
    change ((normalParameters R).map f.toRingHom).originalC = f (cCoord R)
    rw [← Parameters.map_originalC, (normalParameters_inverse R).2.1]
    rfl

/-- The original coordinate algebra represents exactly the nondegenerate
normalized coefficient data. -/
def normalParameterEquiv : (CoordinateRing R →ₐ[R] T) ≃ Parameters T where
  toFun := normalParameterOfAlgHom R
  invFun := normalParameterEval R
  left_inv := normalParameterEval_ofAlgHom R
  right_inv := normalParameterOfAlgHom_eval R

section Naturality
variable {U : Type*} [CommRing U] [Algebra R U]

theorem normalParameterOfAlgHom_comp (f : T →ₐ[R] U)
    (g : CoordinateRing R →ₐ[R] T) :
    normalParameterOfAlgHom R (f.comp g) =
      (normalParameterOfAlgHom R g).map f.toRingHom := by
  apply Parameters.ext <;> rfl

theorem normalParameterEval_map (f : T →ₐ[R] U) (p : Parameters T) :
    normalParameterEval R (p.map f.toRingHom) = f.comp (normalParameterEval R p) := by
  apply coordinateAlgHom_ext R
  · simp only [normalParameterEval_bCoord, AlgHom.comp_apply]
    exact (p.map_originalB f.toRingHom).symm
  · simp only [normalParameterEval_cCoord, AlgHom.comp_apply]
    exact (p.map_originalC f.toRingHom).symm

end Naturality
end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.normalParameterEquiv
#print axioms VasiuICM.StandardModularIntegralLevelThree.normalParameterEval_map
