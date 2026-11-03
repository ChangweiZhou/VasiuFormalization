import RequestProject.Reuse.WittHenselianIntegerRoot
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section
namespace VasiuICM
open Polynomial IsLocalRing
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p]

theorem wittRoot_sameResidue (F : ℤ[X]) (hF : F.Monic) (a : R)
    (ha : (F.map (Int.castRingHom R)).IsRoot a)
    (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a)) :
    ∃ w : WittVector p (ResidueField R),
      (F.map (Int.castRingHom (WittVector p (ResidueField R)))).IsRoot w ∧
      WittVector.constantCoeff w = residue R a ∧
      IsUnit ((F.map (Int.castRingHom (WittVector p (ResidueField R)))).derivative.eval w) := by
  have hmap : (F.map (Int.castRingHom R)).map (residue R) =
      F.map (Int.castRingHom (ResidueField R)) := by
    ext n
    simp
  have hmd : (F.map (Int.castRingHom R)).derivative.map (residue R) =
      (F.map (Int.castRingHom (ResidueField R))).derivative := by
    rw [← Polynomial.derivative_map, hmap]
  have hr : (F.map (Int.castRingHom (ResidueField R))).eval (residue R a) = 0 := by
    rw [← hmap, Polynomial.eval_map_apply]
    rw [ha, map_zero]
  have hd : (F.map (Int.castRingHom (ResidueField R))).derivative.eval (residue R a) ≠ 0 := by
    rw [← hmd, Polynomial.eval_map_apply]
    exact (residue_ne_zero_iff_isUnit _).mpr hu
  obtain ⟨w, hw, hc⟩ := wittHenselian_integerRoot p (ResidueField R) F hF (residue R a) hr hd
  refine ⟨w, hw, hc, ?_⟩
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff _ ≠ 0
  have hmw : (F.map (Int.castRingHom (WittVector p (ResidueField R)))).map
      (WittVector.constantCoeff : WittVector p (ResidueField R) →+* ResidueField R) =
      F.map (Int.castRingHom (ResidueField R)) := by
    ext n
    simp
  rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hmw, hc]
  exact hd
end VasiuICM
#print axioms VasiuICM.wittRoot_sameResidue
