import RequestProject.Reuse.WittUnitOfGhostUnits
import RequestProject.Reuse.WittGhostResidueFormula
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

namespace VasiuICM

theorem wittUnit_of_local_residue_ne_zero (p : ℕ) [Fact p.Prime]
    (A k : Type*) [CommRing A] [IsLocalRing A] [Field k] [CharP k p]
    (ρ : A →+* k) (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal A)
    (hp : IsRegular (p:A)) (w : WittVector p A) (hw : ρ (w.coeff 0) ≠ 0) : IsUnit w := by
  apply wittUnit_of_ghost_units p A hp
  intro n
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← hker]
  change ρ (WittVector.ghostComponent n w) ≠ 0
  rw [wittGhost_residue_formula]
  exact pow_ne_zero _ hw

end VasiuICM
