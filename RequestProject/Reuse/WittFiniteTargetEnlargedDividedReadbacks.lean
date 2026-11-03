import RequestProject.Reuse.WittFiniteTargetEnlargedDivided
import RequestProject.Reuse.SemilinearSupCompatibleReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

theorem wittFiniteTargetEnlargedDivided_left (h : I) :
    wittFiniteTargetEnlargedDivided p k n hn hp (submoduleSupAddition B B I K (h,0)) =
      wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp h :=
  semilinearSupCompatibleExtension_left B B B σ I K
    (wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp)
    (wittFiniteTargetRelativeToRing p k n hn) (wittFiniteTargetDivided_overlap p k n hn hp) h

theorem wittFiniteTargetEnlargedDivided_right (z : K) :
    wittFiniteTargetEnlargedDivided p k n hn hp (submoduleSupAddition B B I K (0,z)) =
      wittFiniteTargetRelativeToRing p k n hn z :=
  semilinearSupCompatibleExtension_right B B B σ I K
    (wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp)
    (wittFiniteTargetRelativeToRing p k n hn) (wittFiniteTargetDivided_overlap p k n hn hp) z
end VasiuICM
