import RequestProject.Reuse.TruncatedPolynomialNilEvaluation

/-! M1907 compiler-free draft. Actual adjacent-degree coherence only.
No representation, coordinate bijection, or functor-map assumption. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilEvaluation
open TruncatedPolynomialNilAlgebra
universe uA uσ uX
variable (A : Type uA) [CommRing A] (σ : Type uσ)
  (X : AugmentationNilAlgebra.{uA,uX} A) (v : σ → X) (n : ℕ)
  (hpow : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ (n + 1) = ⊥)

include hpow in
/-- Bound increase is a theorem about the same actual augmentation kernel. -/
theorem nextBound :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ ((n + 1) + 1) = ⊥ := by
  apply le_antisymm _ bot_le
  exact (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))).trans (le_of_eq hpow)

/-- The proof argument is irrelevant, without identifying different degrees. -/
theorem evaluation_bound_irrel
    (hpow' : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ (n + 1) = ⊥) :
    evaluation A σ X v n hpow = evaluation A σ X v n hpow' := rfl

variable (hnext : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ ((n + 1) + 1) = ⊥)

/-- Quotient coherence follows on all polynomial representatives, not a postulated ideal ext rule. -/
theorem ambientEval_step_apply (q : quotient A σ (n + 1)) :
    ambientEval A σ X v n hpow (ambientStep A σ n q) =
      ambientEval A σ X v (n + 1) hnext q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rfl

theorem ambientEval_step :
    (ambientEval A σ X v n hpow).comp (ambientStep A σ n) =
      ambientEval A σ X v (n + 1) hnext := by
  apply DFunLike.ext
  intro q
  exact ambientEval_step_apply A σ X v n hpow hnext q

/-- Literal adjacent nonunital algebra step, proved using native ideal representatives. -/
theorem evaluation_step_apply (x : object A σ (n + 1)) :
    evaluation A σ X v n hpow (step A σ n x) =
      evaluation A σ X v (n + 1) hnext x := by
  obtain ⟨p, rfl⟩ := mkIdeal_surjective A σ (n + 1) x
  rfl

theorem evaluation_step :
    (evaluation A σ X v n hpow).comp (step A σ n) =
      evaluation A σ X v (n + 1) hnext := by
  apply DFunLike.ext
  intro x
  exact evaluation_step_apply A σ X v n hpow hnext x

/-- Specialization uses the derived next bound, not an additional assumption. -/
theorem evaluation_step_nextBound :
    (evaluation A σ X v n hpow).comp (step A σ n) =
      evaluation A σ X v (n + 1) (nextBound A X n hpow) :=
  evaluation_step A σ X v n hpow (nextBound A X n hpow)

end VasiuICM.TruncatedPolynomialNilEvaluation

set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.TruncatedPolynomialNilEvaluation.nextBound
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.nextBound
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_bound_irrel
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_bound_irrel
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_step_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_step_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_step
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_step
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step_nextBound
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_step_nextBound
