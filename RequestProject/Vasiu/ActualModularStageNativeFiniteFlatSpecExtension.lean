import RequestProject.Vasiu.ActualModularStageNativeGlobalSpecComparison
import RequestProject.Vasiu.ActualModularStageNativeGlobalSectionsFree
import RequestProject.Reuse.AtPrimeNativeGlobalSectionsFree
import RequestProject.Vasiu.ActualModularFiniteStageLocalArithmetic
import RequestProject.Reuse.NativePairPreimageCover

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open CategoryTheory AlgebraicGeometry
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStage_exists_nativeFiniteFlatSpecExtension"
/-- A genuine finite-flat finitely presented Spec extension of the original finite-flat scheme on the produced punctured open. No Hopf structure is claimed. -/
theorem actualModularStage_exists_nativeFiniteFlatSpecExtension
    (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
    (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
    [Q.IsPrime]
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    ∃ f : Polynomial (basePrime p hp).localRing,
      coefficientParameterPrime (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) =
          Ideal.span {(p : Polynomial (basePrime p hp).localRing), f} ∧
      let yc := coefficientParameterLocalMap (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)
        (algebraMap (Polynomial (basePrime p hp).localRing)
          (CoefficientParameterLocalRing (basePrime p hp).localRing
            (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)
      let y := finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q yc
      maximalIdeal (Localization.AtPrime Q) = Ideal.span {(p : Localization.AtPrime Q), y} ∧
      (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y :
        Set (Spec (CommRingCat.of (Localization.AtPrime Q)))) =
        {q | q ≠ IsLocalRing.closedPoint (Localization.AtPrime Q)} ∧
      ∀ (D : Scheme) (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).toScheme),
        IsFinite g → Flat g → LocallyOfFinitePresentation g →
        let A := CommRingCat.of (Localization.AtPrime Q)
        let U := pairOpen A (p : Localization.AtPrime Q) y
        let s := nativeGlobalSpecMap A (g ≫ U.ι)
        IsFinite s ∧ Flat s ∧ LocallyOfFinitePresentation s ∧
          CategoryTheory.IsPullback D.toSpecΓ g s U.ι := by
  have hdonor := actualModularStage_exists_nativeGlobalSections_finite_free p hp h5 i Q hpQ hd
  rcases hdonor with ⟨f, hf⟩
  refine ⟨f, hf.1, ?_⟩
  dsimp only at hf ⊢
  refine ⟨hf.2.1, hf.2.2.1, ?_⟩
  intro D g hfin hflat hlfp
  letI := hfin
  letI := hflat
  letI := hlfp
  letI := actualModularFiniteStageLocal_noetherian p hp h5 i Q
  have hprops := nativeGlobalSpecMap_finite_flat_lfp
    (CommRingCat.of (Localization.AtPrime Q)) (g ≫ (pairOpen _ _ _).ι)
    (hf.2.2.2 D g hfin hflat hlfp)
  exact ⟨hprops.1, hprops.2.1, hprops.2.2,
    atPrimeNativeGlobalSpec_isPullback
      (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier
      Q (p : Localization.AtPrime Q) _ g⟩

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_exists_nativeFiniteFlatSpecExtension
