import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! If the actual short three-division polynomial splits completely, and every
listed root also lies on the cubic with y=0, both short coefficients vanish.
Multiplicities are retained in the polynomial equality; roots are NOT assumed
distinct. This algebraic lemma is intended for a weighted residue scaling,
not as a standalone torsion-to-good-reduction criterion.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.WeierstrassSplitThreeDivisionCubicRoots
open WeierstrassCurve Polynomial
variable {F : Type*} [Field F]

lemma short_threeDivision_eval (W : WeierstrassCurve F) [W.IsShortNF] (x : F) :
    W.Ψ₃.eval x = 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 := by
  simp only [WeierstrassCurve.Ψ₃, eval_add, eval_mul, eval_pow, eval_ofNat,
    eval_X, eval_C, W.b₂_of_isShortNF, W.b₄_of_isShortNF,
    W.b₆_of_isShortNF, W.b₈_of_isShortNF]
  ring

private lemma eval_split (W : WeierstrassCurve F) (xs : Fin 4 → F)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i))) (x : F) :
    W.Ψ₃.eval x = 3 * ∏ i : Fin 4, (x - xs i) := by
  simp only [hs, eval_mul, eval_C, eval_prod, eval_sub, eval_X]

/-- Literal splitting plus the actual cubic equations, with repeated roots
allowed, forces the normalized residue equation to be cuspidal. -/
theorem coefficients_eq_zero_of_split_threeDivision_cubic_roots
    (W : WeierstrassCurve F) [W.IsShortNF]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (xs : Fin 4 → F)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)))
    (hf : ∀ i, xs i ^ 3 + W.a₄ * xs i + W.a₆ = 0) :
    W.a₄ = 0 ∧ W.a₆ = 0 := by
  let r : F := xs 0
  have hp : W.Ψ₃.eval r = 0 := by
    rw [eval_split W xs hs]
    have hz : (∏ i : Fin 4, (r - xs i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) (sub_self _)
    rw [hz, mul_zero]
  rw [short_threeDivision_eval W] at hp
  have hf0 : r ^ 3 + W.a₄ * r + W.a₆ = 0 := hf 0
  have hd2 : (3 * r ^ 2 + W.a₄) ^ 2 = 0 := by
    linear_combination 12 * r * hf0 - hp
  have hd : 3 * r ^ 2 + W.a₄ = 0 := eq_zero_of_pow_eq_zero hd2
  have ha : W.a₄ = -3 * r ^ 2 := by linear_combination hd
  have hb : W.a₆ = 2 * r ^ 3 := by linear_combination hf0 - r * hd
  have hpneg : W.Ψ₃.eval (-3 * r) = 0 := by
    rw [short_threeDivision_eval W, ha, hb]
    ring
  rw [eval_split W xs hs] at hpneg
  have hz : (∏ i : Fin 4, (-3 * r - xs i)) = 0 :=
    (mul_eq_zero.mp hpneg).resolve_left h3
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  have hxi : xs i = -3 * r := (sub_eq_zero.mp hi).symm
  have hfneg := hf i
  rw [hxi, ha, hb] at hfneg
  have hrpow : 16 * r ^ 3 = 0 := by linear_combination -hfneg
  have h16 : (16 : F) ≠ 0 := by
    convert pow_ne_zero 4 h2 using 1 <;> norm_num
  have hr : r = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hrpow).resolve_left h16)
  constructor
  · simpa [hr] using! ha
  · simpa [hr] using! hb

end VasiuICM.WeierstrassSplitThreeDivisionCubicRoots
#print axioms VasiuICM.WeierstrassSplitThreeDivisionCubicRoots.short_threeDivision_eval
#print axioms VasiuICM.WeierstrassSplitThreeDivisionCubicRoots.coefficients_eq_zero_of_split_threeDivision_cubic_roots
