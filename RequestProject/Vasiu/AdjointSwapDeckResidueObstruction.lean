import RequestProject.Vasiu.StandardModularAdelicPeriodSwap
import RequestProject.Vasiu.StandardModularDeckLift
import RequestProject.Vasiu.StandardModularAdjointPrimeToPLevel
import RequestProject.Vasiu.StandardModularIntegralResidueThree
import RequestProject.Vasiu.StandardModularPrincipalLevelEquality
import RequestProject.Vasiu.GL2AdjointEntryFormulas
import Mathlib.Tactic.LinearCombination

/-! Explicit adjoint residue obstructions. These are level nonmembership
calculations only; they do not rule out a rational double-quotient relation. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.AdjointSwapDeckResidueObstruction
open StandardModularPeriodUniformization StandardModularDeckLift

/-- The diagonal entry detecting the actual swap in the adjoint representation. -/
theorem representation_swap_entry {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) = !![0, 1; 1, 0]) :
    (GL2Adjoint.representation R g : Matrix (Fin 3) (Fin 3) R) 0 0 = -1 := by
  have h := GL2Adjoint.representation_mul_det g 0 0
  rw [hg] at h
  norm_num [Matrix.det_fin_two] at h
  linear_combination -h

/-- The native historical D is [[1,1],[0,-1]], not a diagonal matrix. -/
theorem representation_deck_entry {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) = !![1, 1; 0, -1]) :
    (GL2Adjoint.representation R g : Matrix (Fin 3) (Fin 3) R) 1 1 = -1 := by
  have h := GL2Adjoint.representation_mul_det g 1 1
  rw [hg] at h
  norm_num [Matrix.det_fin_two] at h
  linear_combination -h

theorem integralMap_neg_two :
    rationalFiniteAdeleIntegralMap (-2 : RationalFiniteAdeleIntegralProduct) =
      (-2 : RationalFiniteAdeleRing) := by
  change GeneralLinearTwoFiniteAdeleCompactness.integralRingHom
    (-2 : RationalFiniteAdeleIntegralProduct) = _
  rw [map_neg, map_ofNat]

theorem not_finiteAdeleIntegralMultiple_neg_two :
    ¬ finiteAdeleIntegralMultiple 3 (-2 : RationalFiniteAdeleRing) := by
  intro h
  rw [← integralMap_neg_two] at h
  have hz := (integralFiniteAdeleModThree_eq_zero_iff_multiple
    (-2 : RationalFiniteAdeleIntegralProduct)).mpr h
  rw [map_neg, map_ofNat] at hz
  norm_num at hz
  exact (by decide : (2 : ZMod 3) ≠ 0) hz

/-- At p≥5 the omitted p-component cannot remove the obstruction at three. -/
theorem not_awayFromPIntegralMultiple_neg_two
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ awayFromPIntegralMultiple p hp 3 (-2 : RationalAwayFromPAdeleRing p hp) := by
  intro h
  apply not_finiteAdeleIntegralMultiple_neg_two
  have hi : (-2 : RationalFiniteAdeleRing) ∈ rationalFiniteAdeleIntegralSet :=
    ⟨(-2 : RationalFiniteAdeleIntegralProduct), integralMap_neg_two⟩
  apply (finiteAdeleIntegralMultiple_iff_away p 3 hp
    (three_coprime_of_prime_five_le p hp hp5).symm (by norm_num) _ hi).mpr
  simpa only [map_neg, map_ofNat] using! h

#print axioms representation_swap_entry
#print axioms representation_deck_entry
#print axioms not_finiteAdeleIntegralMultiple_neg_two
#print axioms not_awayFromPIntegralMultiple_neg_two
end VasiuICM.AdjointSwapDeckResidueObstruction
