import RequestProject.Vasiu.ActualModularStageArithmetic

open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve

theorem actualRefinedModularStage_smooth_flat_surjective
    (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) (j : Under i) :
    Smooth (originalStageArithmeticMap (basePrime p hp).localRing j.right) ∧
    Flat (originalStageArithmeticMap (basePrime p hp).localRing j.right) ∧
    Surjective (originalStageArithmeticMap (basePrime p hp).localRing j.right) :=
  actualModularStage_smooth_flat_surjective p hp h5 j.right

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualRefinedModularStage_smooth_flat_surjective
