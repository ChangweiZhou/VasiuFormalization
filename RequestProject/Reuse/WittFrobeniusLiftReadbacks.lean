import RequestProject.Reuse.WittFrobeniusLiftHom
import Mathlib.RingTheory.WittVector.Frobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] (σ : A →+* A)
variable (hp : IsRegular (p : A)) (hσ : ∀ a : A, (p : A) ∣ σ a - a^p)

theorem wittFrobeniusLiftHom_coeff_zero (x : A) :
    (wittFrobeniusLiftHom p A σ hp hσ x).coeff 0 = x := by
  have h := wittFrobeniusLiftHom_ghost p A σ hp hσ x 0
  simpa only [WittVector.ghostComponent_apply, aeval_wittPolynomial,
    zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, pow_one, one_mul, Function.iterate_zero_apply] using h

theorem wittFrobeniusLiftHom_injective :
    Function.Injective (wittFrobeniusLiftHom p A σ hp hσ) := by
  intro x y h
  have hc := congrArg (fun w : WittVector p A => w.coeff 0) h
  simpa only [wittFrobeniusLiftHom_coeff_zero] using! hc

theorem wittFrobeniusLiftHom_frobenius (x : A) :
    WittVector.frobenius (wittFrobeniusLiftHom p A σ hp hσ x) =
      wittFrobeniusLiftHom p A σ hp hσ (σ x) := by
  apply wittGhost_injective_of_regular p A hp
  funext n
  change WittVector.ghostComponent n _ = WittVector.ghostComponent n _
  rw [WittVector.ghostComponent_frobenius, wittFrobeniusLiftHom_ghost,
    wittFrobeniusLiftHom_ghost, Function.iterate_succ_apply]

end VasiuICM
