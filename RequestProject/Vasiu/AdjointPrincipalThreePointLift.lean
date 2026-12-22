import RequestProject.Vasiu.AdjointPrincipalThreeMatrixLift
import RequestProject.Vasiu.AdjointIntegralFiniteAdelePointLift

noncomputable section
namespace VasiuICM.GL2Adjoint
open AffineGroupHopf GeneralLinearCoordinate ModularCurveShimura

/-- Actual adjoint principal-level membership gives the congruence of the
matrix of any exact GL₂ lift. No residue or image-subgroup premise is added. -/
theorem principalAdjointPoint_lift_away_congruence
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (y : pgl2.Points RationalFiniteAdeleRing)
    (hy : y ∈ (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp hp5)).subgroup)
    (g : gl2.Points RationalFiniteAdeleRing)
    (hg : Hom.pointsMap adjointQuotient g = y) :
    ∀ i j : Fin 3, awayFromPIntegralMultiple p hp 3
      (rationalFiniteAdeleAwayRestriction p hp
        ((representation RationalFiniteAdeleRing
          (affineGroupPointsMulEquiv (Fin 2) ℚ g)) i j -
            if i = j then 1 else 0)) := by
  have he : affineGroupPointsMulEquiv (Fin 3) ℚ (Hom.pointsMap adjointImageInclusion y) =
      representation RationalFiniteAdeleRing (affineGroupPointsMulEquiv (Fin 2) ℚ g) := by
    rw [← hg, ← Hom.pointsMap_comp, adjoint_factorization, pointsMap_adjointBialgHom_matrix]
  have hc : generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp 3
      (affineGroupPointsMulEquiv (Fin 3) ℚ
        (Hom.pointsMap adjointImageInclusion (adjointFiniteAdeleAwayRestrictionPointHom p hp y))) :=
    hy.2.2
  intro i j
  rw [← he, map_sub]
  have h := hc i j
  change awayFromPIntegralMultiple p hp 3
    (rationalFiniteAdeleAwayRestriction p hp
      ((affineGroupPointsMulEquiv (Fin 3) ℚ (Hom.pointsMap adjointImageInclusion y)) i j) -
        if i = j then 1 else 0) at h
  split_ifs at h ⊢ <;> simpa only [map_one, map_zero] using! h

/-- Every point of the literal production adjoint principal-three subgroup
has a lift in the literal production cover subgroup, with exact quotient
projection. This is stronger than the existing one-way MapsTo inclusion. -/
theorem principalThreeAdjointPoint_exists_principalLift
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (y : pgl2.Points RationalFiniteAdeleRing)
    (hy : y ∈ (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp hp5)).subgroup) :
    ∃ g : gl2.Points RationalFiniteAdeleRing,
      g ∈ (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup ∧
      Hom.pointsMap adjointQuotient g = y := by
  obtain ⟨g, hg, hgy⟩ := integralAdjointPoint_exists_integralLift y hy.1
  have hint : generalLinearTwoMatrixIntegral (affineGroupPointsMulEquiv (Fin 2) ℚ g) := hg
  obtain ⟨h, hh, hrep⟩ := exists_principalThreeMatrix_same_adjoint p hp
    (three_coprime_of_prime_five_le p hp hp5).symm
    (affineGroupPointsMulEquiv (Fin 2) ℚ g) hint
    (principalAdjointPoint_lift_away_congruence p hp hp5 y hy g hgy)
  let g' : gl2.Points RationalFiniteAdeleRing :=
    (affineGroupPointsMulEquiv (Fin 2) ℚ).symm h
  refine ⟨g', ?_, ?_⟩
  · rw [standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal]
    change affineGroupPointsMulEquiv (Fin 2) ℚ
      ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm h) ∈ generalLinearTwoMatrixPrincipalLevel 3
    rw [MulEquiv.apply_symm_apply]
    exact hh
  · rw [← hgy]
    apply GL2AdjointIntegralLevel.adjointImageInclusion_isClosedImmersion.pointsMap_injective
      RationalFiniteAdeleRing
    apply (affineGroupPointsMulEquiv (Fin 3) ℚ).injective
    rw [← Hom.pointsMap_comp, ← Hom.pointsMap_comp, adjoint_factorization,
      pointsMap_adjointBialgHom_matrix, pointsMap_adjointBialgHom_matrix]
    change representation RationalFiniteAdeleRing
      ((affineGroupPointsMulEquiv (Fin 2) ℚ)
        ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm h)) = _
    rw [MulEquiv.apply_symm_apply]
    exact hrep

#print axioms principalAdjointPoint_lift_away_congruence
#print axioms principalThreeAdjointPoint_exists_principalLift
end VasiuICM.GL2Adjoint
