import RequestProject.Reuse.WittFiniteTargetEnlargedDividedReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "D" => wittFiniteTargetEnlargedDivided p k n hn hp
local notation "T" => wittFiniteTargetRelativeDivided p k n hn

/-- Exact scalar input for the normal-coordinate theorem; no frame record is unfolded. -/
theorem wittFiniteTargetEnlargedDivided_kernel_inclusion (z : K) :
    D ⟨(z:B), (show K ≤ I ⊔ K from le_sup_right) z.property⟩ = (T z : B) := by
  have he : (⟨(z:B), (show K ≤ I ⊔ K from le_sup_right) z.property⟩ : ↥(I ⊔ K)) =
      submoduleSupAddition B B I K (0,z) := by
    apply Subtype.ext
    change (z:B) = 0 + (z:B)
    exact (zero_add (z:B)).symm
  have hi := congrArg D he
  have hd := wittFiniteTargetEnlargedDivided_right p k n hn hp z
  have ht := wittFiniteTargetRelativeToRing_apply p k n hn z
  exact hi.trans (hd.trans ht)


end VasiuICM
