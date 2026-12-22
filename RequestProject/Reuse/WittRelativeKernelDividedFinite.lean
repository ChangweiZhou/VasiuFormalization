import RequestProject.Reuse.WittRelativeKernelDividedFrobenius
import Mathlib.Logic.Function.Iterate

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
local notation "K" => RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B)

theorem wittRelativeKernelDividedFrobenius_iterate_coeff (hJ : (RingHom.ker f)^2=⊥)
    (z : K) (r n : ℕ) :
    (((wittRelativeKernelDividedFrobenius p A B f hJ)^[r]) z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+r) := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',wittRelativeKernelDividedFrobenius_coeff,ih]
    congr 1
    omega

theorem wittRelativeKernelDividedFrobenius_finite_support (hJ : (RingHom.ker f)^2=⊥)
    (z : K) (hz : ∃ M : ℕ, ∀ n ≥ M, (z : WittVector p A).coeff n = 0) :
    ∃ M : ℕ, ∀ n ≥ M,
      (wittRelativeKernelDividedFrobenius p A B f hJ z : WittVector p A).coeff n = 0 := by
  obtain ⟨M,hM⟩ := hz
  exact ⟨M,fun n hn => hM (n+1) (le_trans hn (Nat.le_succ n))⟩

theorem wittRelativeKernelDividedFrobenius_locally_nilpotent (hJ : (RingHom.ker f)^2=⊥)
    (z : K) (hz : ∃ M : ℕ, ∀ n ≥ M, (z : WittVector p A).coeff n = 0) :
    ∃ r : ℕ, ((wittRelativeKernelDividedFrobenius p A B f hJ)^[r]) z = 0 := by
  obtain ⟨M,hM⟩ := hz
  refine ⟨M,?_⟩
  apply Subtype.ext
  apply WittVector.ext
  intro n
  rw [wittRelativeKernelDividedFrobenius_iterate_coeff]
  simpa only [Submodule.coe_zero,WittVector.zero_coeff] using! hM (n+M) (Nat.le_add_left _ _)
end VasiuICM
