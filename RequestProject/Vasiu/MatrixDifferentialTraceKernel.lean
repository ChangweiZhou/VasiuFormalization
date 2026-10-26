import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Module

/-! Module-valued matrix trace contraction. Derivative entries lie in M,
not in a ring. All products below multiply scalar matrices only. -/
noncomputable section
universe v
namespace VasiuICM.MatrixDifferentialTrace
open scoped BigOperators
variable {K P M : Type*} [CommRing K] [CommRing P] [Algebra K P]
  [AddCommGroup M] [Module P M] [Module K M] [IsScalarTower K P M]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

def tracePair (A : Matrix ι ι P) (Z : Matrix ι ι M) : M :=
  ∑ i, ∑ j, A i j • Z j i

def entryDerivative (D : Derivation K P M) (A : Matrix ι ι P) : Matrix ι ι M :=
  fun i j => D (A i j)

lemma sum_reverse (f : ι → ι → ι → M) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, f i j k := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma tracePair_add_left (A B : Matrix ι ι P) (Z : Matrix ι ι M) :
    tracePair (A+B) Z = tracePair A Z + tracePair B Z := by
  simp [tracePair, add_smul, Finset.sum_add_distrib]

lemma tracePair_smul_left (a : P) (A : Matrix ι ι P) (Z : Matrix ι ι M) :
    tracePair (a • A) Z = a • tracePair A Z := by
  simp [tracePair, smul_smul, Finset.smul_sum]

lemma tracePair_entryDerivative_add (D : Derivation K P M)
    (A B C : Matrix ι ι P) :
    tracePair A (entryDerivative D (B+C)) =
      tracePair A (entryDerivative D B) + tracePair A (entryDerivative D C) := by
  simp [tracePair, entryDerivative, smul_add, Finset.sum_add_distrib]

lemma tracePair_entryDerivative_smul (D : Derivation K P M)
    (a : K) (A B : Matrix ι ι P) :
    tracePair A (entryDerivative D (a • B)) =
      a • tracePair A (entryDerivative D B) := by
  simp only [tracePair, entryDerivative, Matrix.smul_apply, Derivation.map_smul,
    RingHom.id_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm (A i j) a (D (B j i))

lemma tracePair_entryDerivative_one (D : Derivation K P M) (A : Matrix ι ι P) :
    tracePair A (entryDerivative D 1) = 0 := by
  unfold tracePair entryDerivative
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j = i <;> simp [Matrix.one_apply, h]

lemma tracePair_entryDerivative_mul (D : Derivation K P M)
    (A B C : Matrix ι ι P) :
    tracePair A (entryDerivative D (B*C)) =
      tracePair (A*B) (entryDerivative D C) +
        tracePair (C*A) (entryDerivative D B) := by
  simp only [tracePair, entryDerivative, Matrix.mul_apply, map_sum,
    Derivation.leibniz, smul_add, Finset.sum_add_distrib,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  · rw [sum_reverse]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]

end VasiuICM.MatrixDifferentialTrace


#print axioms VasiuICM.MatrixDifferentialTrace.tracePair_entryDerivative_mul
