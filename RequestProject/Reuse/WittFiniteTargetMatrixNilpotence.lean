import RequestProject.Reuse.FiniteSemilinearMatrixNilpotence
import RequestProject.Reuse.WittFiniteTargetRelativeReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "T" => wittFiniteTargetRelativeDivided p k n hn

/-- Any finite matrix acting after the actual relative shift is pointwise nilpotent.
The matrix is arbitrary; identification with a window feedback operator is not asserted. -/
theorem wittFiniteTargetMatrix_locally_nilpotent {ι : Type*} [Fintype ι]
    (a : ι → ι → B) :
    ∀ x : ι → K, ∃ r : ℕ, (finiteSemilinearMatrixValue B σ K T a)^[r] x = 0 := by
  exact finiteSemilinearMatrixValue_locally_nilpotent B σ K T a
    (wittFiniteTargetRelativeDivided_locally_nilpotent p k n hn)

end VasiuICM
