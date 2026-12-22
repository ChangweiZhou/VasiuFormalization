import RequestProject.External.FLT.LevelThreeNormalForm.Normalization
import RequestProject.Vasiu.StandardModularLevelThreeNormalFamily

/-! # From genuine normalized coordinate markings to the original classifier

The six-field coordinate level predicate and a proved normal-form condition
supply all coefficients, equations and unit conditions of the original
ring's normalized parameter functor. No representing comparison is assumed.
-/

noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open VasiuFLT.ModularCurve StandardModularLevelThreeNormalInverse

variable {T : Type*} [CommRing T]

/-- Extract the actual reduced parameters from a normalized marked equation. -/
def markedNormalParameters (W : WeierstrassCurve T) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (hN : IsNormalForm 3 W D)
    (hΔ : IsUnit W.Δ) : Parameters T := by
  have hn := (isNormalForm_three W D).mp hN
  have h2 := hn.1
  have h4 := hn.2.1
  have h6 := hn.2.2.1
  have hx := hn.2.2.2.1
  have hq := hn.2.2.2.2.2
  have hd : IsUnit D.xQ := by
    have h := LevelNormalFormBody.isUnit_sub_of_isUnit_indepElt W
      (le_refl 3) hD.isUnit_indepElt_PQ
    simpa only [hx, sub_zero] using! h
  have heq : D.xQ ^ 2 + W.a₁ * D.xQ ^ 2 + W.a₃ * D.xQ = D.xQ ^ 3 := by
    have h := hD.equation_Q
    rw [WeierstrassCurve.Affine.equation_iff, ← hq] at h
    simp only [h2, h4, h6, zero_mul, add_zero] at h
    linear_combination h
  have hpsi : 3 * D.xQ ^ 4 + W.a₁ ^ 2 * D.xQ ^ 3 +
      3 * W.a₁ * W.a₃ * D.xQ ^ 2 + 3 * W.a₃ ^ 2 * D.xQ = 0 := by
    have h := hD.preΨ_Q
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl, WeierstrassCurve.preΨ_three,
      LevelNormalFormBody.eval_Ψ₃] at h
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, h2, h4, h6] at h
    linear_combination h
  have hr := relations_of_equation_and_psi W.a₁ W.a₃ D.xQ hd heq hpsi
  have he : W.Δ = W.a₃ ^ 3 * (W.a₁ ^ 3 - 27 * W.a₃) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, h2, h4, h6]
    ring
  rw [he] at hΔ
  exact {
    a := W.a₁
    b := W.a₃
    d := D.xQ
    b_formula := hr.1
    level_relation := hr.2
    d_isUnit := hd
    b_isUnit := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp
      (isUnit_of_mul_isUnit_left hΔ)
    smooth_isUnit := isUnit_of_mul_isUnit_right hΔ }

theorem markedNormalParameters_curve (W : WeierstrassCurve T) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (hN : IsNormalForm 3 W D)
    (hΔ : IsUnit W.Δ) : (markedNormalParameters W D hD hN hΔ).curve = W := by
  obtain ⟨h2, h4, h6, hx, hy, hq⟩ := (isNormalForm_three W D).mp hN
  ext <;> first | rfl | exact h2.symm | exact h4.symm | exact h6.symm

/-- Every actual normalized marked equation has exactly one classifying map
from the original B,C ring, with its second marked coordinate preserved. -/
theorem existsUnique_markedNormalClassifyingMap
    (R : Type) [CommRing R] [Algebra R T]
    (W : WeierstrassCurve T) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) (hN : IsNormalForm 3 W D)
    (hΔ : IsUnit W.Δ) :
    ∃! f : CoordinateRing R →ₐ[R] T,
      (normalCurve R).map f.toRingHom = W ∧
      f (normalSecondCoord R) = D.xQ := by
  have h := existsUnique_normalFamily R (markedNormalParameters W D hD hN hΔ)
  rw [markedNormalParameters_curve] at h
  exact h

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.existsUnique_markedNormalClassifyingMap
