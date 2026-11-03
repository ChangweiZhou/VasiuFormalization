import RequestProject.Reuse.FlatAlgebraPairScalarRecovery
import RequestProject.Vasiu.ActualModularStageRegularPair
import RequestProject.Reuse.AtPrimeNativeGlobalSectionsFree
import RequestProject.Vasiu.ActualModularFiniteStageLocalArithmetic
import RequestProject.Reuse.NativePairPreimageCover

noncomputable section
open scoped TensorProduct
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open CategoryTheory AlgebraicGeometry
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStage_exists_nativeScalarSectionRecovery"
/-- Canonical scalar recovery for the actual base and tensor square of native H; no product-scheme identification is assumed or claimed. -/
theorem actualModularStage_exists_nativeScalarSectionRecovery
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
      Function.Bijective (pairGlobalSectionMap (CommRingCat.of (Localization.AtPrime Q))
        (p : Localization.AtPrime Q) y) ∧
      ∀ (D : Scheme) (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).toScheme),
        IsFinite g → Flat g → LocallyOfFinitePresentation g →
        letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime Q))
          (g ≫ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).ι) ⊤
        Function.Bijective (pairGlobalSectionMap
          (CommRingCat.of (Γ(D,⊤) ⊗[Localization.AtPrime Q] Γ(D,⊤)))
          (algebraMap (Localization.AtPrime Q) (Γ(D,⊤) ⊗[Localization.AtPrime Q] Γ(D,⊤)) (p : Localization.AtPrime Q))
          (algebraMap (Localization.AtPrime Q) (Γ(D,⊤) ⊗[Localization.AtPrime Q] Γ(D,⊤)) y)) := by
  have hdonor := actualModularStage_exists_regular_pair p hp h5 i Q hpQ hd
  rcases hdonor with ⟨f, hf⟩
  refine ⟨f, hf.1, ?_⟩
  dsimp only at hf ⊢
  have hs := hf.2.2.2.2
  refine ⟨hs.1, pairOpen_eq_punctured _ _ _ hs.1,
    pairGlobalSectionMap_bijective (CommRingCat.of (Localization.AtPrime Q)) _ _ hs.2.1 hs.2.2, ?_⟩
  intro D g hfin hflat hlfp
  letI := hfin
  letI := hflat
  letI := hlfp
  letI := actualModularFiniteStageLocal_noetherian p hp h5 i Q
  have hfree := atPrimeNativeGlobalSections_finite_free
    (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier
    Q (p : Localization.AtPrime Q) _ g hs.2.1 hs.2.2 hs.1
  letI := nativeSpecSectionAlgebra (CommRingCat.of (Localization.AtPrime Q))
    (g ≫ (pairOpen _ _ _).ι) ⊤
  letI : Module.Free (Localization.AtPrime Q) Γ(D,⊤) := hfree.2
  exact flatTensorPairGlobalSectionMap_bijective (Localization.AtPrime Q) Γ(D,⊤)
    (p : Localization.AtPrime Q) _ hs.2.1 hs.2.2

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_exists_nativeScalarSectionRecovery
