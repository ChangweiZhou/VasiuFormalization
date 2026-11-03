import RequestProject.Reuse.WittFiniteTargetRelativeReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

def wittFiniteTargetRelativeToRing : K →ₛₗ[σ] B :=
  (RingHom.ker (wittFiniteTargetStepMap p k n hn)).subtype.comp
    (wittFiniteTargetRelativeDivided p k n hn)

theorem wittFiniteTargetRelativeToRing_apply (z : K) :
    wittFiniteTargetRelativeToRing p k n hn z =
      (wittFiniteTargetRelativeDivided p k n hn z : B) := rfl

theorem wittFiniteTargetDivided_overlap (hp : 3≤p) (h : I) (z : K)
    (he : (h:B)=(z:B)) :
    wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp h =
      wittFiniteTargetRelativeToRing p k n hn z := by
  have hh : (h:B)∈K := he.symm ▸ z.property
  have hz : (⟨h,hh⟩:K)=z := Subtype.ext he
  have ho := wittFiniteTargetRelativeDivided_ordinary p k n hn hp h hh
  exact ho.symm.trans (congrArg (fun w : K =>
    (wittFiniteTargetRelativeDivided p k n hn w : B)) hz)
end VasiuICM
