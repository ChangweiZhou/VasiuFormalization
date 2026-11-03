import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Module.Projective

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] [IsLocalRing A]
  (P L : Type*) [AddCommGroup P] [Module A P] [AddCommGroup L] [Module A L]
  [Module.Finite A P] [Module.Projective A P]

theorem localProjectiveSummand_exists_finBasis
    (i : L →ₗ[A] P) (s : P →ₗ[A] L) (h : s.comp i = LinearMap.id) :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) A L) := by
  have hs : Function.Surjective s := fun l => ⟨i l, LinearMap.congr_fun h l⟩
  letI : Module.Finite A L := Module.Finite.of_surjective s hs
  letI : Module.Projective A L := Module.Projective.of_split i s h
  letI : Module.Free A L := Module.free_of_flat_of_isLocalRing
  exact ⟨Module.finrank A L, ⟨Module.finBasis A L⟩⟩

end VasiuICM
