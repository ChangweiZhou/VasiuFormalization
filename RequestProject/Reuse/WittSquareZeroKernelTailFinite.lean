import RequestProject.Reuse.WittSquareZeroKernelTailSemilinear
import Mathlib.Logic.Function.Iterate

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
local notation "K" J => RingHom.ker (WittVector.map (Ideal.Quotient.mk J) :
  WittVector p A →+* WittVector p (A ⧸ J))

theorem wittSquareZeroKernelTail_iterate_coeff (J : Ideal A) (z : K J) (r n : ℕ) :
    (((wittSquareZeroKernelTail p A J)^[r]) z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+r) := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',wittSquareZeroKernelTail_coeff,ih]
    congr 1
    omega

theorem wittSquareZeroKernelTail_finite_support (J : Ideal A) (z : K J)
    (hz : ∃ M : ℕ, ∀ n ≥ M, (z : WittVector p A).coeff n = 0) :
    ∃ M : ℕ, ∀ n ≥ M, (wittSquareZeroKernelTail p A J z : WittVector p A).coeff n = 0 := by
  obtain ⟨M,hM⟩ := hz
  exact ⟨M,fun n hn => hM (n+1) (le_trans hn (Nat.le_succ n))⟩

theorem wittSquareZeroKernelTail_locally_nilpotent (J : Ideal A) (z : K J)
    (hz : ∃ M : ℕ, ∀ n ≥ M, (z : WittVector p A).coeff n = 0) :
    ∃ r : ℕ, ((wittSquareZeroKernelTail p A J)^[r]) z = 0 := by
  obtain ⟨M,hM⟩ := hz
  refine ⟨M,?_⟩
  apply Subtype.ext
  apply WittVector.ext
  intro n
  rw [wittSquareZeroKernelTail_iterate_coeff]
  simpa only [Submodule.coe_zero,WittVector.zero_coeff] using! hM (n+M) (Nat.le_add_left _ _)
end VasiuICM
