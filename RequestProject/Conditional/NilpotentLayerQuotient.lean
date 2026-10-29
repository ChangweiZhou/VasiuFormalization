import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Lean.Elab.Tactic.Omega

/-!
# Quotient layers of a nilpotent ideal

This file formalizes the square-zero calculation in corrected AE.3's second
step using actual quotient classes modulo `N^(j+1)`.  For `j ≥ 1`, products of
two elements of `N^j` lie in `N^(2j) ≤ N^(j+1)`.
-/

namespace VasiuICM

universe uR

variable {R : Type uR} [CommRing R]

/-- Equality in a quotient module, presented by membership of the difference in
the quotienting submodule.  This lets the nilpotent transition consume the
actual `N^(j+1)` quotient layer without replacing quotient equalities by exact
equalities in the ambient endomorphism ring. -/
def CongruentModulo {M : Type*} [AddCommGroup M] [Module R M]
    (L : Submodule R M) (x y : M) : Prop := x - y ∈ L

/-- Congruence modulo a submodule follows from an explicit difference identity. -/
theorem congruentModulo_of_sub_eq {M : Type*} [AddCommGroup M] [Module R M]
    (L : Submodule R M) {x y e : M} (h : x - y = e) (he : e ∈ L) :
    CongruentModulo L x y := by
  rw [CongruentModulo, h]
  exact he

/-- **Square-zero image of `N^j/N^(j+1)` in corrected AE.3.**  Two actual
classes represented by elements of `N^j` multiply to zero in the quotient by
`N^(j+1)`. -/
theorem layer_square_zero (N : Ideal R) (j : ℕ) (hj : 1 ≤ j)
    {a b : R} (ha : a ∈ N ^ j) (hb : b ∈ N ^ j) :
    Ideal.Quotient.mk (N ^ (j + 1)) (a * b) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.pow_le_pow_right (by omega : j + 1 ≤ j + j)
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul ha hb

/-- **Mixed quadratic vanishing in the next quotient layer of corrected
AE.3.**  If both outer factors lie in `N^j`, then `a*x*b` has zero class modulo
`N^(j+1)` for every ambient `x`. -/
theorem mixed_quadratic_zero (N : Ideal R) (j : ℕ) (hj : 1 ≤ j)
    {a b : R} (ha : a ∈ N ^ j) (hb : b ∈ N ^ j) (x : R) :
    Ideal.Quotient.mk (N ^ (j + 1)) (a * x * b) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hax : a * x ∈ N ^ j := (N ^ j).mul_mem_right x ha
  apply Ideal.pow_le_pow_right (by omega : j + 1 ≤ j + j)
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul hax hb

end VasiuICM

#print axioms VasiuICM.layer_square_zero
