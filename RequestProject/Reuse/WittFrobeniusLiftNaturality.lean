import RequestProject.Reuse.WittFrobeniusLiftReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A B : Type*) [CommRing A] [CommRing B]
variable (σA : A →+* A) (σB : B →+* B)
variable (hpA : IsRegular (p : A)) (hpB : IsRegular (p : B))
variable (hA : ∀ a : A, (p : A) ∣ σA a - a^p)
variable (hB : ∀ b : B, (p : B) ∣ σB b - b^p)

theorem wittFrobeniusLiftHom_naturality (f : A →+* B)
    (hf : ∀ a, f (σA a) = σB (f a)) (a : A) :
    WittVector.map f (wittFrobeniusLiftHom p A σA hpA hA a) =
      wittFrobeniusLiftHom p B σB hpB hB (f a) := by
  apply wittGhost_injective_of_regular p B hpB
  funext n
  change WittVector.ghostComponent n _ = WittVector.ghostComponent n _
  have hg (w : WittVector p A) :
      WittVector.ghostComponent n (WittVector.map f w) =
        f (WittVector.ghostComponent n w) := by
    simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial,
      map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff]
  rw [hg, wittFrobeniusLiftHom_ghost, wittFrobeniusLiftHom_ghost]
  clear hg
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]

end VasiuICM
