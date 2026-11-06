import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Matrix.Mul

/-! UNCOMPILED row-unit prerequisite, not a block decomposition or freeness theorem. -/
namespace VasiuICM
universe uA uI

theorem localMatrixFactorization_exists_unit_in_row :
    ∀ (A : Type uA) [CommRing A] [IsLocalRing A]
      (ι : Type uI) [Fintype ι] [DecidableEq ι]
      (E : A) (hE : E ∉ (IsLocalRing.maximalIdeal A) ^ 2)
      (Φ Ψ : Matrix ι ι A),
      Φ * Ψ = E • (1 : Matrix ι ι A) →
      ∀ i : ι, ∃ j : ι, IsUnit (Φ i j) ∨ IsUnit (Ψ j i) := by
  intro A _ _ ι _ _ E hE Φ Ψ hprod i
  classical
  by_contra h
  have hΦ : ∀ j, Φ i j ∈ IsLocalRing.maximalIdeal A := by
    intro j
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => h ⟨j, Or.inl hu⟩
  have hΨ : ∀ j, Ψ j i ∈ IsLocalRing.maximalIdeal A := by
    intro j
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => h ⟨j, Or.inr hu⟩
  have hsum : (∑ j, Φ i j * Ψ j i) ∈
      IsLocalRing.maximalIdeal A * IsLocalRing.maximalIdeal A := by
    exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_mul (hΦ j) (hΨ j)
  have hdiag : (∑ j, Φ i j * Ψ j i) = E := by
    have hi := congrArg (fun M : Matrix ι ι A => M i i) hprod
    simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] using hi
  apply hE
  rw [pow_two]
  exact hdiag ▸ hsum

end VasiuICM
#print axioms VasiuICM.localMatrixFactorization_exists_unit_in_row
