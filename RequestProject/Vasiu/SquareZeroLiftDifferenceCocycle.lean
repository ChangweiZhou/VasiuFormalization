import Mathlib.RingTheory.Derivation.ToSquareZero
import Mathlib.Tactic.Abel

/-! Differences of actual lifts: independence of the action on the square-zero
ideal and the literal additive cocycle identity. No global lift is assumed. -/
namespace VasiuICM.EtaleDeformation
universe u
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
variable [Algebra R B] [Algebra R C]
variable (I : Ideal C)

theorem squareZero_lift_action_independent (hI : I ^ 2 = ⊥)
    (f g : B →ₐ[R] C)
    (e : (Ideal.Quotient.mkₐ R I).comp f = (Ideal.Quotient.mkₐ R I).comp g)
    (x : B) (y : I) : f x * (y : C) = g x * (y : C) := by
  have hz : (f x - g x) * (y : C) = 0 := by
    apply Ideal.mem_bot.mp
    rw [← hI,pow_two]
    exact Ideal.mul_mem_mul
      (diffToIdealOfQuotientCompEq I f g e x).property y.property
  exact sub_eq_zero.mp (by simpa only [sub_mul] using! hz)

theorem lift_difference_cocycle (f₀ f₁ f₂ : B →ₐ[R] C)
    (e₀₁ : (Ideal.Quotient.mkₐ R I).comp f₀ = (Ideal.Quotient.mkₐ R I).comp f₁)
    (e₁₂ : (Ideal.Quotient.mkₐ R I).comp f₁ = (Ideal.Quotient.mkₐ R I).comp f₂) :
    diffToIdealOfQuotientCompEq I f₀ f₂ (e₀₁.trans e₁₂) =
      diffToIdealOfQuotientCompEq I f₀ f₁ e₀₁ +
        diffToIdealOfQuotientCompEq I f₁ f₂ e₁₂ := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change f₀ x - f₂ x = (f₀ x - f₁ x) + (f₁ x - f₂ x)
  abel

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.squareZero_lift_action_independent
#print axioms VasiuICM.EtaleDeformation.lift_difference_cocycle
