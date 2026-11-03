import RequestProject.Reuse.WittGhostRegularInjectivity
import Mathlib.RingTheory.WittVector.Teichmuller

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittTeichmuller_mul_coeff (hp : IsRegular (p : A))
    (a : A) (w : WittVector p A) (n : ℕ) :
    (WittVector.teichmuller p a * w).coeff n = a^(p^n) * w.coeff n := by
  have he : WittVector.teichmuller p a * w =
      WittVector.mk p (fun i => a^(p^i) * w.coeff i) := by
    apply wittGhost_injective_of_regular p A hp
    funext m
    change WittVector.ghostComponent m _ = WittVector.ghostComponent m _
    rw [map_mul, WittVector.ghostComponent_teichmuller]
    simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum, mul_pow, ← pow_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← pow_add, Nat.add_sub_of_le him]
    ring
  exact congrArg (fun v : WittVector p A => v.coeff n) he

end VasiuICM
