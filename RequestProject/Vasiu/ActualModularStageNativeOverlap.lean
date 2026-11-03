import RequestProject.Vasiu.ActualModularStageChartValues
import RequestProject.Reuse.AtPrimeNativeOverlapTransitionReadbacks
import RequestProject.Vasiu.ActualModularStageLeftPatchAction
import RequestProject.Vasiu.ActualModularStageRightPatchAction
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
variable [Q.IsPrime] (f : Polynomial (basePrime p hp).localRing)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))).toScheme)
variable [IsFinite g]

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageLeftOverlapComparison"
def actualModularStageLeftOverlapComparison := atPrimeLeftOverlapComparison (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageRightOverlapComparison"
def actualModularStageRightOverlapComparison := atPrimeRightOverlapComparison (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeOverlapTransition"
def actualModularStageNativeOverlapTransition := atPrimeNativeOverlapTransition (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageLeftOverlapComparison
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageRightOverlapComparison
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeOverlapTransition
