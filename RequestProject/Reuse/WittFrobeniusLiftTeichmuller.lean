import RequestProject.Reuse.WittFrobeniusLiftReadbacks
import Mathlib.RingTheory.WittVector.Teichmuller

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] (σ : A →+* A)
variable (hp : IsRegular (p : A)) (hσ : ∀ a : A, (p : A) ∣ σ a - a^p)

theorem wittFrobeniusLiftHom_teichmuller (a : A) (ha : σ a = a^p) :
    wittFrobeniusLiftHom p A σ hp hσ a = WittVector.teichmuller p a := by
  apply wittGhost_injective_of_regular p A hp
  funext n
  change WittVector.ghostComponent n _ = WittVector.ghostComponent n _
  rw [wittFrobeniusLiftHom_ghost, WittVector.ghostComponent_teichmuller]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, ha, ← pow_mul, pow_succ']

end VasiuICM
