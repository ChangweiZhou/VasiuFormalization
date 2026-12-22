import RequestProject.Vasiu.AdjointSwapDeckResidueObstruction

/-! Nonmembership in the actual production adjoint congruence level.
This is not a statement about rational double-quotient equivalence. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.AdjointSwapDeckResidueObstruction
open ModularCurveShimura GeneralLinearCoordinate AffineGroupHopf
open StandardModularPeriodUniformization StandardModularDeckLift

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

def awayCoverPoint (g : rationalGroup.Points RationalFiniteAdeleRing) :
    rationalGroup.Points (RationalAwayFromPAdeleRing p hp) :=
  Points.mapAlg rationalGroup (rationalFiniteAdeleAwayRestrictionAlgHom p hp) g

theorem awayCoverPoint_matrix_entry (g : rationalGroup.Points RationalFiniteAdeleRing)
    (i j : Fin 2) :
    (affineGroupPointsMulEquiv (Fin 2) ℚ (awayCoverPoint p hp g) :
      Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) i j =
    rationalFiniteAdeleAwayRestriction p hp
      ((affineGroupPointsMulEquiv (Fin 2) ℚ g :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j) := rfl

/-- Membership imposes the literal adjoint matrix congruence on the restricted
cover point; this uses no surjectivity or image-level equality. -/
theorem adjoint_level_implies_away_congruence
    (g : rationalGroup.Points RationalFiniteAdeleRing)
    (hg : Hom.pointsMap GL2Adjoint.adjointQuotient g ∈
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup) :
    generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp 3
      (GL2Adjoint.representation (RationalAwayFromPAdeleRing p hp)
        (affineGroupPointsMulEquiv (Fin 2) ℚ (awayCoverPoint p hp g))) := by
  have h := hg.2
  have hn : adjointFiniteAdeleAwayRestrictionPointHom p hp
      (Hom.pointsMap GL2Adjoint.adjointQuotient g) =
      Hom.pointsMap GL2Adjoint.adjointQuotient (awayCoverPoint p hp g) := by
    apply Points.ext
    intro a
    rfl
  change GeneralLinearIntegralCompactness.matrixIntegral _
      (affineGroupPointsMulEquiv (Fin 3) ℚ
        (Hom.pointsMap GL2Adjoint.adjointImageInclusion
          (adjointFiniteAdeleAwayRestrictionPointHom p hp
            (Hom.pointsMap GL2Adjoint.adjointQuotient g)))) ∧
    generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp 3
      (affineGroupPointsMulEquiv (Fin 3) ℚ
        (Hom.pointsMap GL2Adjoint.adjointImageInclusion
          (adjointFiniteAdeleAwayRestrictionPointHom p hp
            (Hom.pointsMap GL2Adjoint.adjointQuotient g)))) at h
  rw [hn, ← Hom.pointsMap_comp, GL2Adjoint.adjoint_factorization,
    GL2Adjoint.pointsMap_adjointBialgHom_matrix] at h
  exact h.2

theorem swap_adjoint_not_mem :
    Hom.pointsMap GL2Adjoint.adjointQuotient adelicSwapPoint.val ∉
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup := by
  intro h
  have hc := adjoint_level_implies_away_congruence p hp hp5 adelicSwapPoint.val h 0 0
  have hm : (affineGroupPointsMulEquiv (Fin 2) ℚ
      (awayCoverPoint p hp adelicSwapPoint.val) :
      Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) = !![0, 1; 1, 0] := by
    apply Matrix.ext
    intro i j
    rw [awayCoverPoint_matrix_entry, adelicSwapPoint_matrix, adelicSwapLift_eq_integer]
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.GeneralLinearGroup.map_apply, integerSwapMatrix]
  rw [representation_swap_entry _ hm] at hc
  apply not_awayFromPIntegralMultiple_neg_two p hp hp5
  simpa only [ite_true, show (-1 : RationalAwayFromPAdeleRing p hp) - 1 = -2 by ring] using! hc

theorem deck_adjoint_not_mem :
    Hom.pointsMap GL2Adjoint.adjointQuotient deckCoverPoint ∉
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup := by
  intro h
  have hc := adjoint_level_implies_away_congruence p hp hp5 deckCoverPoint h 1 1
  have hm : (affineGroupPointsMulEquiv (Fin 2) ℚ
      (awayCoverPoint p hp deckCoverPoint) :
      Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) = !![1, 1; 0, -1] := by
    apply Matrix.ext
    intro i j
    rw [awayCoverPoint_matrix_entry]
    change rationalFiniteAdeleAwayRestriction p hp
      ((affineGroupPointsMulEquiv (Fin 2) ℚ
        ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm deckMatrix) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j) = _
    rw [MulEquiv.apply_symm_apply, deckMatrix_entry]
    fin_cases i <;> fin_cases j <;> norm_num [deckIntMatrix]
  rw [representation_deck_entry _ hm] at hc
  apply not_awayFromPIntegralMultiple_neg_two p hp hp5
  simpa only [ite_true, show (-1 : RationalAwayFromPAdeleRing p hp) - 1 = -2 by ring] using! hc

#print axioms awayCoverPoint_matrix_entry
#print axioms adjoint_level_implies_away_congruence
#print axioms swap_adjoint_not_mem
#print axioms deck_adjoint_not_mem
end VasiuICM.AdjointSwapDeckResidueObstruction
