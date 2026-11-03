import RequestProject.Reuse.WittFiniteTargetStepOrdinarySurjective

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "Iup" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)

include hp

theorem wittFiniteTargetEnlargedIdeal_eq_kernel :
    Iup ⊔ K = RingHom.ker ((wittFiniteTargetConstantCoeff p k n hn).comp
      (wittFiniteTargetStepMap p k n hn)) := by
  have h := Ideal.comap_map_of_surjective (wittFiniteTargetStepMap p k n hn)
    (wittFiniteTargetStepMap_surjective p k n hn) Iup
  have hm := wittFiniteTargetStepMap_ordinary_ideal p k n hn hp
  have hc := congrArg (Ideal.comap (wittFiniteTargetStepMap p k n hn)) hm
  exact h.symm.trans hc
end VasiuICM
