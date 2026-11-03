import RequestProject.Reuse.WittFiniteTargetStepDivided

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "Bdown" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Iup" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "Idown" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)

include hp

theorem wittFiniteTargetStepKernelMap_surjective :
    Function.Surjective (wittFiniteTargetStepKernelMap p k n hn) := by
  intro z
  have hs := wittFiniteTargetStepMap_surjective p k n hn
    (wittFiniteTargetDividedFrobenius p k n hn hp z)
  obtain ⟨a,ha⟩ := hs
  let u : Iup := ⟨wittFiniteTargetVerschiebung p k (n+1)
    (Nat.succ_le_succ (Nat.zero_le n)) hp a, by
      change (WittVector.verschiebung (p:=p) (a : WittVector p _)).coeff 0 = 0
      exact WittVector.verschiebung_coeff_zero (p:=p) _⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change wittFiniteTargetStepMap p k n hn
    (wittFiniteTargetVerschiebung p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp a) = (z:Bdown)
  have hv := wittFiniteTargetStepMap_verschiebung p k n hn hp a
  have he := congrArg (wittFiniteTargetVerschiebung p k n hn hp) ha
  have hz := wittFiniteTargetDividedFrobenius_verschiebung p k n hn hp z
  exact hv.trans (he.trans hz)

theorem wittFiniteTargetStepMap_ordinary_ideal :
    Ideal.map (wittFiniteTargetStepMap p k n hn) Iup = Idown := by
  have hs := wittFiniteTargetStepMap_surjective p k n hn
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := (Ideal.mem_map_iff_of_surjective
      (wittFiniteTargetStepMap p k n hn) hs).mp hy
    have hm := (wittFiniteTargetStepKernelMap p k n hn ⟨x,hx⟩).property
    change wittFiniteTargetStepMap p k n hn x ∈ Idown at hm
    exact hxy ▸ hm
  · intro y hy
    have hd := wittFiniteTargetStepKernelMap_surjective p k n hn hp ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hd
    apply (Ideal.mem_map_iff_of_surjective (wittFiniteTargetStepMap p k n hn) hs).mpr
    refine ⟨(x:Bup),x.property,?_⟩
    exact congrArg (fun z : Idown => (z:Bdown)) hx
end VasiuICM
