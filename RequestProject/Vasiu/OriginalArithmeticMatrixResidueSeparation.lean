import RequestProject.Vasiu.OriginalArithmeticResidueSeparation
import RequestProject.Vasiu.AwayIntegralMatrixResidue

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open GeneralLinearTwoAwayFromPCompactness

theorem originalArithmetic_matrix_residues_separate (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (g h : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))
    (he : ∀ i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing),
      awayIntegralMatrixResidue p hp i.val.val (by have := i.val.two_le; omega)
        (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) g =
      awayIntegralMatrixResidue p hp i.val.val (by have := i.val.two_le; omega)
        (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) h) : g = h := by
  have hl : awayIntegralMatrixLift p hp g = awayIntegralMatrixLift p hp h := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    apply originalArithmetic_residues_separate p hp hp5
    intro i
    exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val.val) => M.val a b) (he i)
  apply Subtype.ext
  rw [← awayIntegralMatrixLift_spec p hp g,← awayIntegralMatrixLift_spec p hp h,hl]

end VasiuICM
#print axioms VasiuICM.originalArithmetic_matrix_residues_separate
