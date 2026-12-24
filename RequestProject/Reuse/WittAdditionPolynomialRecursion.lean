import Mathlib.RingTheory.WittVector.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]
local notation "P" => MvPolynomial (Fin 2 × ℕ) ℤ

theorem wittAdditionPolynomial_sum (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * WittVector.wittAdd p i ^ (p^(n-i)) =
      (∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * (X (0,i) : P) ^ (p^(n-i))) +
      ∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i) * (X (1,i) : P) ^ (p^(n-i)) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) + X 1) n
  simpa only [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow,
    bind₁_C_right, bind₁_X_right, map_add, rename_C, rename_X, WittVector.wittAdd,
    aeval_C, aeval_X, MvPolynomial.algebraMap_eq] using h

end VasiuICM
