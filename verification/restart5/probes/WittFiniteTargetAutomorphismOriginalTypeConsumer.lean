import RequestProject.Reuse.WittFiniteTargetNormalAutomorphismLift
noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "r" => wittFiniteTargetStepMap p k n hn
local notation "P" => ((l → A) × (t → A))
local notation "PB" => ((l → B) × (t → B))

example (V : PB ≃ₗ[B] PB) :
    ∃ U : P ≃ₗ[A] P,
      (∀ v : P, finiteCoordinateReduction A B r l t (U v) =
        V (finiteCoordinateReduction A B r l t v)) ∧
      finiteCoordinateAutomorphismReduction A B r l t U = V := by
  exact wittFiniteTargetNormalAutomorphism_exists_lift p k n hn l t V
end VasiuICM
#print axioms VasiuICM.wittFiniteTargetNormalAutomorphism_exists_lift
