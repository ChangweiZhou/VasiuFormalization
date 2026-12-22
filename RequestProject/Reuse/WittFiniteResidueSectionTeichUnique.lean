import RequestProject.Reuse.LocalPrimeToResidueRootUnique
import RequestProject.Reuse.WittGhostResidueFormula
import RequestProject.Reuse.WittGhostRegularInjectivity
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A k : Type*) [CommRing A] [IsLocalRing A]
variable [Field k] [Fintype k] [CharP k p]

theorem wittFiniteResidueSection_teich_unique (hp : IsRegular (p : A)) (ρ : A →+* k)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal A)
    (s t : WittVector p k →+* WittVector p A)
    (hs : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (ht : (WittVector.map ρ).comp t = RingHom.id (WittVector p k)) (a : k) :
    s (WittVector.teichmuller p a) = t (WittVector.teichmuller p a) := by
  by_cases ha : a=0
  · subst a
    simp
  apply wittGhost_injective_of_regular p A hp
  funext n
  change WittVector.ghostComponent n _ = WittVector.ghostComponent n _
  have hsr : ρ ((s (WittVector.teichmuller p a)).coeff 0) = a := by
    have h := congrArg (fun w : WittVector p k => w.coeff 0) (RingHom.congr_fun hs (WittVector.teichmuller p a))
    simpa using! h
  have htr : ρ ((t (WittVector.teichmuller p a)).coeff 0) = a := by
    have h := congrArg (fun w : WittVector p k => w.coeff 0) (RingHom.congr_fun ht (WittVector.teichmuller p a))
    simpa using! h
  have hn : ((Fintype.card k - 1 : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero)), Nat.cast_one,
      FiniteField.cast_card_eq_zero, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  apply localPrimeToResidueRoot_unique A k ρ hker (Fintype.card k-1) hn
  · rw [wittGhost_residue_formula, wittGhost_residue_formula, hsr, htr]
  · rw [wittGhost_residue_formula, hsr]
    exact pow_ne_zero _ ha
  · have he : (WittVector.teichmuller p a)^(Fintype.card k-1) = 1 := by
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha, map_one]
    have hsa := congrArg (fun w : WittVector p k => WittVector.ghostComponent n (s w)) he
    have hta := congrArg (fun w : WittVector p k => WittVector.ghostComponent n (t w)) he
    simp only [map_pow, map_one] at hsa hta
    exact hsa.trans hta.symm

end VasiuICM
