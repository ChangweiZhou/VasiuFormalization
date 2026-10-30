import RequestProject.Vasiu.OriginalPrescribedStageFamilyMarkedComparison
import RequestProject.Vasiu.OriginalMarkedComparisonSwapBaseChange

/-! Actual exchanged comparison obtained by symbolic marked-swap transport;
the coefficient ring map is kept literally the original transition map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AbelianSchemeCore
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

def originalStageSwapTransitionIso :=
  OriginalMarkedFamily.swapBaseChangeIso (originalStageMarkedFamily R D)
    (originalStageMarkedFamily R E) (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
    (originalStageFamilyBaseChangeIso R hij hthree D E)

theorem originalStageSwapTransitionIso_marked :
    OriginalMarkedCarrierComparison (originalStageMarkedFamily R E).swap.family
      ((originalStageMarkedFamily R D).swap.baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).family
      (originalStageMarkedFamily R E).swap.first (originalStageMarkedFamily R E).swap.second
      ((originalStageMarkedFamily R D).swap.baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).first
      ((originalStageMarkedFamily R D).swap.baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).second
      (originalStageSwapTransitionIso R hij hthree D E) :=
  OriginalMarkedFamily.markedComparison_swapBaseChange (originalStageMarkedFamily R D)
    (originalStageMarkedFamily R E) (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
    (originalStageFamilyBaseChangeIso R hij hthree D E)
    (originalStageFamilyBaseChangeIso_marked R hij hthree D E)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapTransitionIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapTransitionIso_marked
