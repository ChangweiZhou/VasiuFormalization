import RequestProject.Vasiu.StandardModularLevelThreeNormalRepresentation

/-! # The actual universal property for normalized marked equations

Every nondegenerate normalized level-three equation is obtained from the
existing normalized universal equation by a unique algebra map that also
preserves the second marked coordinate. This concerns explicit Weierstrass
presentations; local presentations and descent for arbitrary elliptic schemes
are not asserted here.
-/

noncomputable section

namespace VasiuICM.StandardModularLevelThreeNormalInverse.Parameters

variable {T : Type*} [CommRing T] (p : Parameters T)

def curve : WeierstrassCurve T := ⟨p.a, 0, p.b, 0, 0⟩

theorem curve_delta : p.curve.Δ = p.b ^ 3 * (p.a ^ 3 - 27 * p.b) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem curve_isElliptic : p.curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, p.curve_delta]
  exact (p.b_isUnit.pow 3).mul p.smooth_isUnit

theorem curve_firstPoint : p.curve.toAffine.Equation 0 0 := by
  rw [WeierstrassCurve.Affine.equation_zero]
  rfl

theorem curve_secondPoint : p.curve.toAffine.Equation p.d p.d := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [curve, zero_mul, add_zero]
  have h := (equation_and_psi_of_relations p.a p.b p.d p.b_formula p.level_relation).1
  linear_combination h

end VasiuICM.StandardModularLevelThreeNormalInverse.Parameters

namespace VasiuICM.StandardModularIntegralLevelThree
open StandardModularLevelThreeNormalInverse
variable (R : Type) [CommRing R]
variable {T : Type*} [CommRing T] [Algebra R T]

/-- Pullback of the actual normalized universal equation is the prescribed equation. -/
theorem normalParameterEval_curve (p : Parameters T) :
    (normalCurve R).map (normalParameterEval R p).toRingHom = p.curve := by
  ext <;> simp only [WeierstrassCurve.map, Parameters.curve, normalCurve_a₂,
    normalCurve_a₄, normalCurve_a₆, map_zero]
  · exact normalParameterEval_a1 R p
  · exact normalParameterEval_a3 R p

/-- The curve and marked coordinate determine a unique map from the original ring. -/
theorem existsUnique_normalFamily (p : Parameters T) :
    ∃! f : CoordinateRing R →ₐ[R] T,
      (normalCurve R).map f.toRingHom = p.curve ∧
      f (normalSecondCoord R) = p.d := by
  refine ⟨normalParameterEval R p,
    ⟨normalParameterEval_curve R p, normalParameterEval_d R p⟩, ?_⟩
  intro f hf
  apply (normalParameterEquiv R).injective
  change normalParameterOfAlgHom R f =
    normalParameterOfAlgHom R (normalParameterEval R p)
  rw [normalParameterOfAlgHom_eval]
  apply Parameters.ext
  · exact congrArg WeierstrassCurve.a₁ hf.1
  · exact congrArg WeierstrassCurve.a₃ hf.1
  · exact hf.2

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.existsUnique_normalFamily
