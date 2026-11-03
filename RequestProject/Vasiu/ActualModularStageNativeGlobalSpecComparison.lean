import RequestProject.Vasiu.ActualModularStageNativeGlobalSectionsPatch
import RequestProject.Reuse.AtPrimeNativeGlobalSpecComparison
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

open CategoryTheory.Limits
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeGlobalSpecMap"
def actualModularStageNativeGlobalSpecMap := nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime Q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))).ι)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeGlobalSpecComparison"
def actualModularStageNativeGlobalSpecComparison := atPrimeNativeGlobalSpecComparison (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeGlobalSpecComparison_over"
theorem actualModularStageNativeGlobalSpecComparison_over :
    D.toSpecΓ ≫ actualModularStageNativeGlobalSpecMap p hp i Q f g = g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))).ι := by
  exact nativeGlobalToSpec_over (CommRingCat.of (Localization.AtPrime Q)) (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))).ι)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeGlobalSpecComparison_fst"
theorem actualModularStageNativeGlobalSpecComparison_fst :
    (actualModularStageNativeGlobalSpecComparison p hp i Q f g).hom ≫ pullback.fst _ _ = D.toSpecΓ := by
  exact atPrimeNativeGlobalSpecComparison_fst (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeGlobalSpecComparison_snd"
theorem actualModularStageNativeGlobalSpecComparison_snd :
    (actualModularStageNativeGlobalSpecComparison p hp i Q f g).hom ≫ pullback.snd _ _ = g := by
  exact atPrimeNativeGlobalSpecComparison_snd (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeGlobalSpecMap
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeGlobalSpecComparison
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeGlobalSpecComparison_over
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeGlobalSpecComparison_fst
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeGlobalSpecComparison_snd
