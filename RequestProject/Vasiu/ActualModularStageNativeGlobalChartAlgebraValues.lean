import RequestProject.Vasiu.ActualModularStageNativeGlobalSectionsPatch
import RequestProject.Reuse.AtPrimeNativeGlobalChartAlgebraValues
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


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeLeftGlobalChartAlgEquiv"
def actualModularStageNativeLeftGlobalChartAlgEquiv := atPrimeNativeLeftGlobalChartAlgEquiv (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeLeftGlobalChartAlgEquiv_algebraMap"
theorem actualModularStageNativeLeftGlobalChartAlgEquiv_algebraMap (h : Γ(D,⊤)) :
    actualModularStageNativeLeftGlobalChartAlgEquiv p hp i Q f g
      (algebraMap Γ(D,⊤) (Localization.Away
        (nativeSpecSectionMap (CommRingCat.of (Localization.AtPrime Q))
          (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))).ι) ⊤ (p : Localization.AtPrime Q))) h) =
      (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairLeftAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) ≤ ⊤ from le_top)).op).hom h := by
  exact atPrimeNativeLeftGlobalChartAlgEquiv_algebraMap (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g h

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeRightGlobalChartAlgEquiv"
def actualModularStageNativeRightGlobalChartAlgEquiv := atPrimeNativeRightGlobalChartAlgEquiv (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageNativeRightGlobalChartAlgEquiv_algebraMap"
theorem actualModularStageNativeRightGlobalChartAlgEquiv_algebraMap (h : Γ(D,⊤)) :
    actualModularStageNativeRightGlobalChartAlgEquiv p hp i Q f g
      (algebraMap Γ(D,⊤) (Localization.Away
        (nativeSpecSectionMap (CommRingCat.of (Localization.AtPrime Q))
          (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))).ι) ⊤ (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))))) h) =
      (D.presheaf.map (homOfLE (show g ⁻¹ᵁ pairRightAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) ≤ ⊤ from le_top)).op).hom h := by
  exact atPrimeNativeRightGlobalChartAlgEquiv_algebraMap (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))) g h

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeLeftGlobalChartAlgEquiv
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeLeftGlobalChartAlgEquiv_algebraMap
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeRightGlobalChartAlgEquiv
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageNativeRightGlobalChartAlgEquiv_algebraMap
