import RequestProject.Reuse.WittGhostRegularInjectivity
import Mathlib.RingTheory.WittVector.TeichmullerSeries

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittTeichmuller_shift_decomposition (w : WittVector p A) :
    WittVector.teichmuller p (w.coeff 0) + WittVector.verschiebung (w.shift 1) = w := by
  have hd : ∀ n, (WittVector.teichmuller p (w.coeff 0)).coeff n = 0 ∨
      (WittVector.verschiebung (w.shift 1)).coeff n = 0 := by
    intro n
    cases n with
    | zero => exact Or.inr rfl
    | succ n => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos n))
  apply WittVector.ext
  intro n
  rw [WittVector.coeff_add_of_disjoint n _ _ hd]
  cases n with
  | zero => simp
  | succ n => simp [WittVector.teichmuller_coeff_pos, WittVector.shift_coeff, Nat.add_comm]

theorem wittFrobenius_teichmuller_regular (hp : IsRegular (p:A)) (a : A) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p (a^p) := by
  apply wittGhost_injective_of_regular p A hp
  funext n
  change WittVector.ghostComponent n _ = WittVector.ghostComponent n _
  rw [WittVector.ghostComponent_frobenius, WittVector.ghostComponent_teichmuller,
    WittVector.ghostComponent_teichmuller, ← pow_mul, pow_succ']

end VasiuICM
