import RequestProject.Vasiu.WeierstrassNonTwoSingular
import RequestProject.Vasiu.WeierstrassCharTwoNonzeroAOneSingular

/-! The native discriminant converse over algebraically closed fields,
including characteristics two and three. -/
noncomputable section
universe u
namespace VasiuICM
variable {K : Type u} [Field K] [IsAlgClosed K]

theorem weierstrass_exists_singular_of_discriminant_zero
    (W : WeierstrassCurve.Affine K) (hΔ : W.Δ = 0) :
    ∃ x y : K, W.Equation x y ∧ W.polynomialX.evalEval x y = 0 ∧
      W.polynomialY.evalEval x y = 0 := by
  by_cases h2 : (2 : K) = 0
  · letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
    exact weierstrass_exists_singular_of_discriminant_zero_charTwo W hΔ
  · exact weierstrass_exists_singular_of_discriminant_zero_two_ne_zero W hΔ h2

end VasiuICM
#print axioms VasiuICM.weierstrass_exists_singular_of_discriminant_zero
