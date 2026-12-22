import RequestProject.Vasiu.AdjointFiniteAdeleIntegralNormalization
import RequestProject.Vasiu.AdjointFiniteAdelePointLift
import RequestProject.Vasiu.StandardModularAdjointLevels

/-! An actual point of the original integral adjoint subgroup has an integral
GL2 lift. Scalar normalization preserves its original quotient point; no
principal-congruence condition or double-quotient conclusion is asserted. -/
noncomputable section
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.GL2Adjoint
open AffineGroupHopf GeneralLinearCoordinate ModularCurveShimura

def normalizedFiniteAdelePoint (g : gl2.Points RationalFiniteAdeleRing) :
    gl2.Points RationalFiniteAdeleRing :=
  (affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    (integralNormalization (affineGroupPointsMulEquiv (Fin 2) ℚ g))

/-- Native point equality, proved through the faithful represented adjoint
embedding and the actual scalar-invariance of its matrix representation. -/
theorem normalizedFiniteAdelePoint_over (g : gl2.Points RationalFiniteAdeleRing) :
    Hom.pointsMap adjointQuotient (normalizedFiniteAdelePoint g) =
      Hom.pointsMap adjointQuotient g := by
  apply GL2AdjointIntegralLevel.adjointImageInclusion_isClosedImmersion.pointsMap_injective
    RationalFiniteAdeleRing
  apply (affineGroupPointsMulEquiv (Fin 3) ℚ).injective
  rw [← Hom.pointsMap_comp, ← Hom.pointsMap_comp, adjoint_factorization,
    pointsMap_adjointBialgHom_matrix, pointsMap_adjointBialgHom_matrix]
  change representation RationalFiniteAdeleRing
      ((affineGroupPointsMulEquiv (Fin 2) ℚ)
        ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm
          (integralNormalization (affineGroupPointsMulEquiv (Fin 2) ℚ g)))) = _
  rw [MulEquiv.apply_symm_apply, integralNormalization_adjoint]

theorem integralAdjointPoint_adjointEntries
    (y : pgl2.Points RationalFiniteAdeleRing)
    (hy : y ∈ standardModularAdjointFiniteAdelicLevel.subgroup) :
    ∀ i j : Fin 3,
      (representation RationalFiniteAdeleRing
        (affineGroupPointsMulEquiv (Fin 2) ℚ (finiteAdeleLiftPoint y))) i j ∈
        rationalFiniteAdeleIntegralSet := by
  have h := hy
  change GeneralLinearIntegralCompactness.matrixIntegral
    StandardModularAdjointCompactness.FiniteAdele.integralRingHom
    (affineGroupPointsMulEquiv (Fin 3) ℚ (Hom.pointsMap adjointImageInclusion y)) at h
  have he : affineGroupPointsMulEquiv (Fin 3) ℚ (Hom.pointsMap adjointImageInclusion y) =
      representation RationalFiniteAdeleRing
        (affineGroupPointsMulEquiv (Fin 2) ℚ (finiteAdeleLiftPoint y)) := by
    calc
      _ = affineGroupPointsMulEquiv (Fin 3) ℚ
          (Hom.pointsMap adjointImageInclusion
            (Hom.pointsMap adjointQuotient (finiteAdeleLiftPoint y))) := by
              rw [finiteAdeleLiftPoint_over]
      _ = _ := by
        rw [← Hom.pointsMap_comp, adjoint_factorization, pointsMap_adjointBialgHom_matrix]
  intro i j
  rw [← he]
  exact h.1 i j

/-- The integral lift is an actual normalized point, not an existential
preservation premise attached to an arbitrary fppf lift. -/
def integralFiniteAdeleLiftPoint (y : pgl2.Points RationalFiniteAdeleRing) :
    gl2.Points RationalFiniteAdeleRing :=
  normalizedFiniteAdelePoint (finiteAdeleLiftPoint y)

theorem integralFiniteAdeleLiftPoint_over (y : pgl2.Points RationalFiniteAdeleRing) :
    Hom.pointsMap adjointQuotient (integralFiniteAdeleLiftPoint y) = y := by
  rw [integralFiniteAdeleLiftPoint, normalizedFiniteAdelePoint_over, finiteAdeleLiftPoint_over]

theorem integralFiniteAdeleLiftPoint_mem
    (y : pgl2.Points RationalFiniteAdeleRing)
    (hy : y ∈ standardModularAdjointFiniteAdelicLevel.subgroup) :
    integralFiniteAdeleLiftPoint y ∈ standardModularCoverFiniteAdelicLevel.subgroup := by
  change generalLinearTwoMatrixIntegral
    ((affineGroupPointsMulEquiv (Fin 2) ℚ)
      ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm
        (integralNormalization (affineGroupPointsMulEquiv (Fin 2) ℚ (finiteAdeleLiftPoint y)))))
  rw [MulEquiv.apply_symm_apply]
  exact integralNormalization_integral _ (integralAdjointPoint_adjointEntries y hy)

theorem integralAdjointPoint_exists_integralLift
    (y : pgl2.Points RationalFiniteAdeleRing)
    (hy : y ∈ standardModularAdjointFiniteAdelicLevel.subgroup) :
    ∃ g : gl2.Points RationalFiniteAdeleRing,
      g ∈ standardModularCoverFiniteAdelicLevel.subgroup ∧
      Hom.pointsMap adjointQuotient g = y :=
  ⟨integralFiniteAdeleLiftPoint y, integralFiniteAdeleLiftPoint_mem y hy,
    integralFiniteAdeleLiftPoint_over y⟩

#print axioms normalizedFiniteAdelePoint_over
#print axioms integralFiniteAdeleLiftPoint_mem
#print axioms integralAdjointPoint_exists_integralLift
end VasiuICM.GL2Adjoint
