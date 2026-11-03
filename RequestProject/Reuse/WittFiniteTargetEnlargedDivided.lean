import RequestProject.Reuse.WittFiniteTargetRelativeToRing
import RequestProject.Reuse.SemilinearSupCompatibleExtension

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

def wittFiniteTargetEnlargedDivided : ↥(I ⊔ K) →ₛₗ[σ] B :=
  semilinearSupCompatibleExtension B B B σ I K
    (wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp)
    (wittFiniteTargetRelativeToRing p k n hn) (wittFiniteTargetDivided_overlap p k n hn hp)

theorem wittFiniteTargetEnlargedDivided_add (h : I) (z : K) :
    wittFiniteTargetEnlargedDivided p k n hn hp (submoduleSupAddition B B I K (h,z)) =
      wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp h +
        wittFiniteTargetRelativeToRing p k n hn z :=
  semilinearSupCompatibleExtension_add B B B σ I K
    (wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp)
    (wittFiniteTargetRelativeToRing p k n hn) (wittFiniteTargetDivided_overlap p k n hn hp) h z

end VasiuICM
