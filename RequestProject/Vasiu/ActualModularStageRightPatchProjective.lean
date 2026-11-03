import RequestProject.Vasiu.ActualModularStageChartValues
import RequestProject.Reuse.NativeAffineChartValueProjective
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
-- Only this exact heavy certificate is excluded from automatic premise suggestions.
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageRightPatch_finite_projective"
-- Only this exact heavy certificate is excluded from automatic premise suggestions.
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageRightPatch_smul"
-- Only this exact heavy certificate is excluded from automatic premise suggestions.

theorem actualModularStageRightPatch_finite_projective [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] :
    let V := (pairRightAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))))
    letI := ((g.app V).hom.comp (actualModularStageRightChartValue p hp i Q f).toRingHom).toAlgebra
    Module.Finite (Localization.Away (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))) Γ(D,g ⁻¹ᵁ V) ∧
      Module.FinitePresentation (Localization.Away (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))) Γ(D,g ⁻¹ᵁ V) ∧
      Module.Projective (Localization.Away (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))) Γ(D,g ⁻¹ᵁ V) := by
  dsimp only
  exact nativeAffineSections_viaChartValue_finite_projective g (pairRightAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))) (Localization.Away (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))) (actualModularStageRightChartValue p hp i Q f)

theorem actualModularStageRightPatch_smul :
    let V := (pairRightAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))))
    letI := ((g.app V).hom.comp (actualModularStageRightChartValue p hp i Q f).toRingHom).toAlgebra
    ∀ (a : (Localization.Away (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))))) (m : Γ(D,g ⁻¹ᵁ V)), a • m = (g.app V).hom ((actualModularStageRightChartValue p hp i Q f) a) * m := by
  dsimp only
  exact nativeAffineSections_viaChartValue_smul g (pairRightAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))) (Localization.Away (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))) (actualModularStageRightChartValue p hp i Q f)

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageRightPatch_finite_projective
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageRightPatch_smul
