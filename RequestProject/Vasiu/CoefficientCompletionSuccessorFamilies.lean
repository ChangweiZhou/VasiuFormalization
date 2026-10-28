import RequestProject.Vasiu.CoefficientCompletionCochainEvaluation

/-! Native completion reconstructed from compatible positive-index coordinates.
This is an inverse-family definition, not a cohomology exactness assertion. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (a : Ideal R)
variable (M : Type u) [AddCommGroup M] [Module R M]

def coefficientCompletionOfSuccessorFamily
    (x : ∀ n : ℕ, M ⧸ (a^(n+1) • (⊤ : Submodule R M)))
    (h : ∀ {m n : ℕ} (hmn : m ≤ n),
      Submodule.factorPow a M (Nat.add_le_add_right hmn 1) (x n) = x m) :
    AdicCompletion a M :=
  ⟨fun n => Submodule.factorPow a M (Nat.le_succ n) (x n), by
    intro m n hmn
    change Submodule.factorPow a M hmn
      (Submodule.factorPow a M (Nat.le_succ n) (x n)) =
        Submodule.factorPow a M (Nat.le_succ m) (x m)
    calc
      _ = Submodule.factorPow a M (hmn.trans (Nat.le_succ n)) (x n) :=
        Submodule.factor_comp_apply _ _ _
      _ = Submodule.factorPow a M (Nat.le_succ m)
          (Submodule.factorPow a M (Nat.add_le_add_right hmn 1) (x n)) :=
        (Submodule.factor_comp_apply _ _ _).symm
      _ = _ := congrArg (Submodule.factorPow a M (Nat.le_succ m)) (h hmn)⟩

theorem coefficientCompletionOfSuccessorFamily_val
    (x : ∀ n : ℕ, M ⧸ (a^(n+1) • (⊤ : Submodule R M)))
    (h : ∀ {m n : ℕ} (hmn : m ≤ n),
      Submodule.factorPow a M (Nat.add_le_add_right hmn 1) (x n) = x m) (n : ℕ) :
    (coefficientCompletionOfSuccessorFamily R a M x h).val (n+1) = x n :=
  h (Nat.le_succ n)

theorem coefficientCompletion_ext_successor {x y : AdicCompletion a M}
    (h : ∀ n : ℕ, x.val (n+1) = y.val (n+1)) : x = y := by
  apply AdicCompletion.ext
  intro n
  calc
    x.val n = Submodule.factorPow a M (Nat.le_succ n) (x.val (n+1)) :=
      (x.property (Nat.le_succ n)).symm
    _ = Submodule.factorPow a M (Nat.le_succ n) (y.val (n+1)) := congrArg _ (h n)
    _ = y.val n := y.property (Nat.le_succ n)

end VasiuICM
#print axioms VasiuICM.coefficientCompletionOfSuccessorFamily
#print axioms VasiuICM.coefficientCompletion_ext_successor
