import RequestProject.Vasiu.ModularCurveLiteralBoundary
import RequestProject.Vasiu.DeligneOnePlusImaginaryEvaluation

/-!
# No map of Shimura data leaves the adjoint datum (Va3 2.4)

The literal modular semantics `ModularCurveLiteralSemantics.MapsDatum` sets the directions
`adjoint → cover` and `adjoint → target` to `False`. This file proves that this exclusion is a
theorem about Shimura data: there is no Hodge-compatible map in these directions.

The argument is the weight. The real point `2 ∈ ℂˣ = 𝕊(ℝ)` lies on the weight cocharacter. The
cover Hodge morphism sends it to the scalar matrix `2`, which is not `1`. The adjoint Hodge morphism
is the cover one followed by `GL₂ → PGL₂`, and the adjoint representation kills scalars, so it
sends `2` to `1`. A map `f` with `f ∘ h_adj = h` would then send `1` to `2 · 1 ≠ 1`.

This is part of roadmap step 5 (Va3 2.4).
-/

noncomputable section

namespace VasiuICM.ModularCurveAdjointMapsNonexistence

open AffineGroupHopf GeneralLinearCoordinate ModularCurveShimura

/-- The real point `2` of the Deligne torus. -/
def twoPoint : DeligneTorus.affineGroup.Points ℝ :=
  DeligneTorus.complexUnitRealPoint (Units.mk0 (2 : ℂ) two_ne_zero)

/-- The adjoint representation kills scalar matrices. -/
theorem representation_scalar {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (a : R) (hg : (g : Matrix (Fin 2) (Fin 2) R) = Matrix.scalar (Fin 2) a) :
    GL2Adjoint.representation R g = 1 := by
  have hconj : GL2Adjoint.conjugationMonoidHom R g = 1 := by
    apply LinearEquiv.ext
    intro X
    change GL2Adjoint.conjugate g X = X
    apply Subtype.ext
    change (g : Matrix (Fin 2) (Fin 2) R) * X.1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = X.1
    have hcomm : (g : Matrix (Fin 2) (Fin 2) R) * X.1 = X.1 * (g : Matrix (Fin 2) (Fin 2) R) := by
      rw [hg]; exact (Matrix.scalar_commute a (fun _ ↦ Commute.all _ _) X.1)
    rw [hcomm, Matrix.mul_assoc]
    have : (g : Matrix (Fin 2) (Fin 2) R) *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [this, Matrix.mul_one]
  simp only [GL2Adjoint.representation, MonoidHom.comp_apply, hconj, map_one]

/-- Points of the inclusion of a quotient Hopf algebra are injective. -/
theorem pointsMap_adjointImageInclusion_injective :
    Function.Injective (Hom.pointsMap (A := ℝ) GL2Adjoint.adjointImageInclusion) := by
  intro f g hfg
  apply Points.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := congrArg (fun q : (GL2Adjoint.gl3).Points ℝ ↦ q a) hfg
  exact this

/-- The cover Hodge morphism sends the point `2` to the scalar matrix `2`. -/
theorem matrix_pointsMap_h_twoPoint :
    affineGroupPointsMulEquiv (Fin 2) ℚ
        (pointsBaseChangeEquiv GL2Adjoint.gl2 ℝ ℝ (Hom.pointsMap h twoPoint)) =
      complexUnitsToGL2 (Units.mk0 (2 : ℂ) two_ne_zero) := by
  rw [← hComplexUnitMatrix_eq]
  simp only [hComplexUnitMatrix, affineGroupBaseChangePointsMulEquiv, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, twoPoint]

theorem complexUnitsToGL2_two_coe :
    ((complexUnitsToGL2 (Units.mk0 (2 : ℂ) two_ne_zero) : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) (2 : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexUnitsToGL2, complexMultiplicationMatrix, Matrix.scalar_apply]

theorem pointsMap_h_twoPoint_ne_one : Hom.pointsMap h twoPoint ≠ 1 := by
  intro h1
  have := matrix_pointsMap_h_twoPoint
  rw [h1, map_one, map_one] at this
  have h2 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ ↦
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) this
  simp only [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_eq] at h2
  rw [complexUnitsToGL2_two_coe] at h2
  simp [Matrix.scalar_apply] at h2

/-- **The adjoint Hodge morphism kills the weight point `2`.** -/
theorem pointsMap_adjointH_twoPoint : Hom.pointsMap adjointH twoPoint = 1 := by
  rw [adjointH_factorization, Hom.pointsMap_comp]
  apply (pointsBaseChangeEquiv GL2Adjoint.pgl2 ℝ ℝ).injective
  rw [map_one]
  change pointsBaseChangeEquiv GL2Adjoint.pgl2 ℝ ℝ
      (Hom.pointsMap (GL2Adjoint.adjointQuotient.baseChange ℝ) (Hom.pointsMap h twoPoint)) = 1
  rw [pointsBaseChangeEquiv_naturality]
  apply pointsMap_adjointImageInclusion_injective
  rw [map_one, ← Hom.pointsMap_comp, GL2Adjoint.adjoint_factorization]
  apply (affineGroupPointsMulEquiv (Fin 3) ℚ).injective
  rw [map_one, GL2Adjoint.pointsMap_adjointBialgHom_matrix]
  apply representation_scalar _ (2 : ℝ)
  rw [matrix_pointsMap_h_twoPoint, complexUnitsToGL2_two_coe]

/-- **No Hodge-compatible map leaves the adjoint datum** towards a datum whose Hodge morphism does
not kill the weight point `2`. -/
theorem not_hodgeMapRealization_of_adjoint {G₁ G₂ : AffineGroupHopf ℚ}
    (f : AffineGroupHopf.Hom G₁ G₂) {R₂ : AffineGroupHopf ℝ}
    {h₂ : AffineGroupHopf.Hom DeligneTorus.affineGroup R₂} (hh₂ : Hom.pointsMap h₂ twoPoint ≠ 1)
    (R : ModularCurveToricTargetHodgeCompatibility.HodgeMapRealization f adjointRealGroup R₂
      adjointH h₂) : False := by
  have := congrArg (fun φ ↦ Hom.pointsMap φ twoPoint) R.realMap_commutes
  simp only [Hom.pointsMap_comp, pointsMap_adjointH_twoPoint, map_one] at this
  exact hh₂ this.symm

/-- The target Hodge morphism does not kill the weight point `2` either: it projects to the cover
Hodge morphism. -/
theorem pointsMap_targetH_twoPoint_ne_one :
    Hom.pointsMap ModularCurveToricTarget.h twoPoint ≠ 1 := by
  intro h1
  apply pointsMap_h_twoPoint_ne_one
  rw [← ModularCurveToricTarget.h_projects_to_modular_h, Hom.pointsMap_comp]
  erw [h1]
  exact map_one _

/-- **Va3 2.4, modular case: there is no map of Shimura data `adjoint → cover`.** -/
theorem not_mapsDatum_adjoint_cover {G₁ G₂ : AffineGroupHopf ℚ}
    (f : AffineGroupHopf.Hom G₁ G₂) :
    ¬ Nonempty (ModularCurveToricTargetHodgeCompatibility.HodgeMapRealization f
      (ModularCurveLiteralSemantics.datumRealGroup .adjoint)
      (ModularCurveLiteralSemantics.datumRealGroup .cover)
      (ModularCurveLiteralSemantics.datumHodge .adjoint)
      (ModularCurveLiteralSemantics.datumHodge .cover)) :=
  fun ⟨R⟩ ↦ not_hodgeMapRealization_of_adjoint f pointsMap_h_twoPoint_ne_one R

/-- **Va3 2.4, modular case: there is no map of Shimura data `adjoint → target`.** -/
theorem not_mapsDatum_adjoint_target {G₁ G₂ : AffineGroupHopf ℚ}
    (f : AffineGroupHopf.Hom G₁ G₂) :
    ¬ Nonempty (ModularCurveToricTargetHodgeCompatibility.HodgeMapRealization f
      (ModularCurveLiteralSemantics.datumRealGroup .adjoint)
      (ModularCurveLiteralSemantics.datumRealGroup .target)
      (ModularCurveLiteralSemantics.datumHodge .adjoint)
      (ModularCurveLiteralSemantics.datumHodge .target)) :=
  fun ⟨R⟩ ↦ not_hodgeMapRealization_of_adjoint f pointsMap_targetH_twoPoint_ne_one R

end VasiuICM.ModularCurveAdjointMapsNonexistence
