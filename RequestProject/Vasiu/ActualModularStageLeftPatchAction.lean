import RequestProject.Vasiu.ActualModularStageLeftPatchProjective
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
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStageLeftPatch_baseAction"

theorem actualModularStageLeftPatch_baseAction (a : Localization.AtPrime Q) :
    let V := (pairLeftAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))))
    letI := ((g.app V).hom.comp (actualModularStageLeftChartValue p hp i Q f).toRingHom).toAlgebra
    algebraMap (Localization.Away (p : Localization.AtPrime Q)) Γ(D,g ⁻¹ᵁ V) (algebraMap (Localization.AtPrime Q) (Localization.Away (p : Localization.AtPrime Q)) a) =
      (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)))).ι).app (PrimeSpectrum.basicOpen (p : Localization.AtPrime Q))
        (((Scheme.ΓSpecIso (CommRingCat.of (Localization.AtPrime Q))).inv ≫ (Spec (CommRingCat.of (Localization.AtPrime Q))).presheaf.map
          (homOfLE (show PrimeSpectrum.basicOpen (p : Localization.AtPrime Q) ≤ ⊤ from le_top)).op).hom a) := by
  dsimp only
  change (g.app (pairLeftAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))))).hom ((actualModularStageLeftChartValue p hp i Q f) (algebraMap (Localization.AtPrime Q) (Localization.Away (p : Localization.AtPrime Q)) a)) = _
  have hread := actualModularStageLeftChartValue_algebraMap p hp i Q f a
  have hc := congrArg ((g.app (pairLeftAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) (finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q (coefficientParameterLocalMap (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) (algebraMap (Polynomial (basePrime p hp).localRing) (CoefficientParameterLocalRing (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f))))).hom) hread
  exact hc

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageLeftPatch_baseAction
