import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Vieta divisibility from actual four-root splitting. No distinctness,
valuation normalization, or reduction conclusion is assumed.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.WeierstrassSplitThreeDivisionCoefficientDivisibility
open Polynomial WeierstrassCurve
variable {R : Type*} [CommRing R]

def pairs (xs : Fin 4 → R) : R :=
  xs 0 * xs 1 + xs 0 * xs 2 + xs 0 * xs 3 +
  xs 1 * xs 2 + xs 1 * xs 3 + xs 2 * xs 3

def triples (xs : Fin 4 → R) : R :=
  xs 0 * xs 1 * xs 2 + xs 0 * xs 1 * xs 3 +
  xs 0 * xs 2 * xs 3 + xs 1 * xs 2 * xs 3

lemma four_root_expansion (xs : Fin 4 → R) :
    (∏ i : Fin 4, (X - C (xs i))) =
      X ^ 4 - C (xs 0 + xs 1 + xs 2 + xs 3) * X ^ 3 +
      C (pairs xs) * X ^ 2 - C (triples xs) * X +
      C (xs 0 * xs 1 * xs 2 * xs 3) := by
  simp only [Fin.prod_univ_succ]
  change (X - C (xs 0)) * ((X - C (xs 1)) * ((X - C (xs 2)) *
    ((X - C (xs 3)) * 1))) = _
  simp only [pairs, triples, C_add, C_mul]
  ring

lemma coefficient_relations (W : WeierstrassCurve R) [W.IsShortNF]
    (xs : Fin 4 → R) (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i))) :
    6 * W.a₄ = 3 * pairs xs ∧ 12 * W.a₆ = -(3 * triples xs) := by
  have hpol : W.Ψ₃ = C 3 * X ^ 4 + C (6 * W.a₄) * X ^ 2 +
      C (12 * W.a₆) * X - C (W.a₄ ^ 2) := by
    simp only [WeierstrassCurve.Ψ₃, W.b₂_of_isShortNF, W.b₄_of_isShortNF,
      W.b₆_of_isShortNF, W.b₈_of_isShortNF, C_mul, C_pow, C_neg, C_ofNat, C_0]
    ring
  rw [four_root_expansion, hpol] at hs
  have htwo := congrArg (fun p : R[X] => p.coeff 2) hs
  have hone := congrArg (fun p : R[X] => p.coeff 1) hs
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X_pow,
    coeff_X_pow, coeff_X, coeff_C] at htwo hone
  norm_num at htwo hone
  constructor
  · linear_combination htwo
  · linear_combination hone

/-- If every one of the four roots is divisible by π, actual native short
coefficients satisfy π²|a4 and π³|a6. Applies also to π² in the later iteration. -/
theorem coefficients_divisible (W : WeierstrassCurve R) [W.IsShortNF]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (π : R) (xs : Fin 4 → R)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)))
    (hx : ∀ i, π ∣ xs i) : π ^ 2 ∣ W.a₄ ∧ π ^ 3 ∣ W.a₆ := by
  classical
  choose z hz using hx
  obtain ⟨hA, hB⟩ := coefficient_relations W xs hs
  have h6 : IsUnit (6 : R) := by convert h2.mul h3 using 1 <;> norm_num
  have h12 : IsUnit (12 : R) := by convert (h2.pow 2).mul h3 using 1 <;> norm_num
  constructor
  · apply h6.dvd_mul_left.mp
    refine ⟨3 * pairs z, ?_⟩
    rw [hA]
    simp only [pairs, hz]
    ring
  · apply h12.dvd_mul_left.mp
    refine ⟨-(3 * triples z), ?_⟩
    rw [hB]
    simp only [triples, hz]
    ring

end VasiuICM.WeierstrassSplitThreeDivisionCoefficientDivisibility
#print axioms VasiuICM.WeierstrassSplitThreeDivisionCoefficientDivisibility.four_root_expansion
#print axioms VasiuICM.WeierstrassSplitThreeDivisionCoefficientDivisibility.coefficient_relations
#print axioms VasiuICM.WeierstrassSplitThreeDivisionCoefficientDivisibility.coefficients_divisible
