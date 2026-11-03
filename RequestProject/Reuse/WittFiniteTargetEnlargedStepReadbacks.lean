import RequestProject.Reuse.WittFiniteTargetEnlargedStepMap

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "Bdown" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Iup" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "Idown" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)

theorem wittFiniteTargetEnlargedStepMap_left (h : Iup) :
    wittFiniteTargetEnlargedStepMap p k n hn hp
      (submoduleSupAddition Bup Bup Iup K (h,0)) =
        wittFiniteTargetStepKernelMap p k n hn h := by
  apply Subtype.ext
  change wittFiniteTargetStepMap p k n hn ((h:Bup)+0) =
    wittFiniteTargetStepMap p k n hn (h:Bup)
  exact congrArg (wittFiniteTargetStepMap p k n hn) (add_zero (h:Bup))

theorem wittFiniteTargetEnlargedStepMap_right (z : K) :
    wittFiniteTargetEnlargedStepMap p k n hn hp
      (submoduleSupAddition Bup Bup Iup K (0,z)) = 0 := by
  apply Subtype.ext
  change wittFiniteTargetStepMap p k n hn (0+(z:Bup)) = 0
  have he := congrArg (wittFiniteTargetStepMap p k n hn) (zero_add (z:Bup))
  exact he.trans z.property
end VasiuICM
