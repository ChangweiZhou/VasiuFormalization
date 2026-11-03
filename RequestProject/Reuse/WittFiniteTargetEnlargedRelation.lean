import RequestProject.Reuse.WittFiniteTargetEnlargedDivided
import RequestProject.Reuse.WittFiniteTargetRelativeToRing
import RequestProject.Reuse.WittFiniteTargetRelativeRelation
import RequestProject.Reuse.SemilinearSupCompatibleRelation

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

theorem wittFiniteTargetEnlargedDivided_frobenius_relation (x : ↥(I ⊔ K)) :
    σ (x:B) = (p:B) * wittFiniteTargetEnlargedDivided p k n hn hp x :=
  semilinearSupCompatibleExtension_relation B σ I K
    (wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp)
    (wittFiniteTargetRelativeToRing p k n hn)
    (wittFiniteTargetDivided_overlap p k n hn hp) (p:B)
    (wittFiniteTargetDividedFrobenius_relation p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp)
    (wittFiniteTargetRelativeDivided_frobenius_relation p k n hn) x
end VasiuICM
