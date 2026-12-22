import RequestProject.Vasiu.OriginalPositiveDegreeLimitAction
import RequestProject.Vasiu.WeightedDiagonalTwoMatrixRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A single positive-degree map, including degree one, is an actual two-stage
word with an arbitrary positive padding degree. No outer integral factor is
commuted through a diagonal and no integral scalar unit is killed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]

theorem originalPositiveDegreeLimitMap_scalarWord (a : originalInvertiblePositiveDegrees R) :
    originalPositiveDegreeLimitMap R a ≫ originalPrescribedSwapLimitMap R ≫
      originalPositiveDegreeLimitMap R a ≫ originalPrescribedSwapLimitMap R = 𝟙 _ := by
  have h := (originalPositiveDegreeLimitIso R a).hom_inv_id
  rw [originalPositiveDegreeLimitIso_hom,originalPositiveDegreeLimitIso_inv] at h
  simpa only [Category.assoc] using! h

theorem originalPositiveDegreeLimitMap_twoStageEncoding
    (f a : originalInvertiblePositiveDegrees R) :
    originalPositiveDegreeLimitMap R (f*a) ≫ originalPrescribedSwapLimitMap R ≫
      originalPositiveDegreeLimitMap R a ≫ originalPrescribedSwapLimitMap R =
        originalPositiveDegreeLimitMap R f := by
  rw [originalPositiveDegreeLimitMap_mul]
  simp only [Category.assoc,originalPositiveDegreeLimitMap_scalarWord,Category.comp_id]

end VasiuICM.StandardModularUniversalProjectiveCurve
namespace VasiuICM

theorem weightedDiagonalTwo_twoStageEncoding {R : Type} [CommRing R] (f a : ℕ) :
    weightedDiagonalTwo (f*a) * (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) R) *
      weightedDiagonalTwo a * (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) R) =
        (a:R) • weightedDiagonalTwo f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weightedDiagonalTwo,Matrix.mul_apply,Fin.sum_univ_two,Nat.cast_mul,mul_comm]

end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPositiveDegreeLimitMap_twoStageEncoding
#print axioms VasiuICM.weightedDiagonalTwo_twoStageEncoding
