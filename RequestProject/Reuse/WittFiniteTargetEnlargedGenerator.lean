import RequestProject.Reuse.WittFiniteTargetEnlargedDividedReadbacks
import RequestProject.Reuse.WittFiniteTargetDividedReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)

/-- The existing ordinary V(1), included in the enlarged ideal. -/
def wittFiniteTargetEnlargedGenerator : ↥(I ⊔ K) :=
  submoduleSupAddition B B I K
    (wittFiniteTargetVOne p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp,0)

theorem wittFiniteTargetEnlargedGenerator_divided :
    wittFiniteTargetEnlargedDivided p k n hn hp
      (wittFiniteTargetEnlargedGenerator p k n hn hp) = 1 := by
  have h := wittFiniteTargetEnlargedDivided_left p k n hn hp
    (wittFiniteTargetVOne p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp)
  have h1 := wittFiniteTargetDividedFrobenius_VOne p k (n+1)
    (Nat.succ_le_succ (Nat.zero_le n)) hp
  exact h.trans h1
end VasiuICM
