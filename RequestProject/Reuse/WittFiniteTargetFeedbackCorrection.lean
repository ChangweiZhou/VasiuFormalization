import RequestProject.Reuse.IdealNormalFeedbackCorrection
import RequestProject.Reuse.WittFiniteTargetRelativeReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "T" => wittFiniteTargetRelativeDivided p k n hn
variable (l t l' t' : Type*) [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
local notation "P" => ((l → B) × (t → B))
local notation "P'" => ((l' → B) × (t' → B))
local notation "Z" => ((l ⊕ t) × (l' ⊕ t') → K)

theorem wittFiniteTargetFeedback_locally_nilpotent
    (U : P ≃ₗ[B] P) (U' : P' ≃ₗ[B] P') :
    ∀ x : Z, ∃ r : ℕ, (idealNormalFeedbackAddHom B p K σ T l t l' t' U U')^[r] x = 0 := by
  exact idealNormalFeedbackAddHom_locally_nilpotent B p K σ T l t l' t'
    (wittFiniteTargetRelativeDivided_locally_nilpotent p k n hn) U U'

/-- The actual relative operator supplies nilpotence; the defect w remains arbitrary input. -/
theorem wittFiniteTargetFeedbackCorrection_existsUnique
    (U : P ≃ₗ[B] P) (U' : P' ≃ₗ[B] P') (w : Z) :
    ∃! x : Z, x - idealNormalFeedbackValue B p K σ T l t l' t' U U' x = w := by
  exact idealNormalFeedbackCorrection_existsUnique B p K σ T l t l' t'
    (wittFiniteTargetRelativeDivided_locally_nilpotent p k n hn) U U' w

end VasiuICM
