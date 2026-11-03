import RequestProject.Reuse.WittFiniteTargetEnlargedStepReadbacks
import RequestProject.Reuse.SemilinearSupCompatibleNaturality

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "Bdown" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Iup" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "Idown" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

theorem wittFiniteTargetEnlargedStepMap_divided (x : ↥(Iup ⊔ K)) :
    wittFiniteTargetStepMap p k n hn (wittFiniteTargetEnlargedDivided p k n hn hp x) =
      wittFiniteTargetDividedFrobenius p k n hn hp
        (wittFiniteTargetEnlargedStepMap p k n hn hp x) := by
  have hleft (h : Iup) :
      wittFiniteTargetStepMap p k n hn
        (wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp h) =
      wittFiniteTargetDividedFrobenius p k n hn hp
        (wittFiniteTargetEnlargedStepMap p k n hn hp
          (submoduleSupAddition Bup Bup Iup K (h,0))) := by
    have hs := wittFiniteTargetStepMap_divided p k n hn hp h
    have hj := wittFiniteTargetEnlargedStepMap_left p k n hn hp h
    have hd := congrArg (wittFiniteTargetDividedFrobenius p k n hn hp) hj
    exact hs.trans hd.symm
  have hright (z : K) :
      wittFiniteTargetStepMap p k n hn (wittFiniteTargetRelativeToRing p k n hn z) =
      wittFiniteTargetDividedFrobenius p k n hn hp
        (wittFiniteTargetEnlargedStepMap p k n hn hp
          (submoduleSupAddition Bup Bup Iup K (0,z))) := by
    have hz := (wittFiniteTargetRelativeDivided p k n hn z).property
    have hj := wittFiniteTargetEnlargedStepMap_right p k n hn hp z
    have hd := congrArg (wittFiniteTargetDividedFrobenius p k n hn hp) hj
    have hzero := map_zero (wittFiniteTargetDividedFrobenius p k n hn hp)
    exact hz.trans (hd.trans hzero).symm
  have hd := semilinearSupCompatibleExtension_naturality Bup Bdown Idown σ Iup K
    (wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp)
    (wittFiniteTargetRelativeToRing p k n hn) (wittFiniteTargetDivided_overlap p k n hn hp)
    (wittFiniteTargetStepMap p k n hn)
    (wittFiniteTargetEnlargedStepMap p k n hn hp).toAddMonoidHom
    (wittFiniteTargetDividedFrobenius p k n hn hp).toAddMonoidHom hleft hright x
  exact hd
end VasiuICM
