import RequestProject.Reuse.AtPrimeNativeGroupExtensionGeometry
import RequestProject.Vasiu.ActualModularStageRegularPair
import RequestProject.Reuse.AtPrimeNativeGlobalSectionsFree
import RequestProject.Vasiu.ActualModularFiniteStageLocalArithmetic
import RequestProject.Reuse.NativePairPreimageCover

noncomputable section
open scoped TensorProduct
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStage_exists_nativeCommGroupExtension"
/-- A genuine finite-flat-LFP group extension on the SAME native Spec Gamma carrier. -/
theorem actualModularStage_exists_nativeCommGroupExtension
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
      ∀ (G : CommGroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).toScheme),
        IsFinite G.hom → Flat G.hom → LocallyOfFinitePresentation G.hom →
        ∃ E : CommGroupSchemeOver (Spec (CommRingCat.of (Localization.AtPrime Q))),
          E.carrier = Spec Γ(G.carrier,⊤) ∧
          IsFinite E.hom ∧ Flat E.hom ∧ LocallyOfFinitePresentation E.hom ∧
          ∃ (a : G.carrier ⟶ E.carrier)
            (ha : a ≫ E.hom = G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).ι),
            IsPullback a G.hom E.hom (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).ι ∧
            (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).ι ≫ E.one = G.one ≫ a ∧
            a ≫ E.inv = G.inv ≫ a ∧
            pullback.map G.hom G.hom E.hom E.hom a a
              (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).ι ha.symm ha.symm ≫ E.mul = G.mul ≫ a := by
  have hdonor := actualModularStage_exists_regular_pair p hp h5 i Q hpQ hd
  rcases hdonor with ⟨f, hf⟩
  refine ⟨f, hf.1, ?_⟩
  dsimp only at hf ⊢
  have hs := hf.2.2.2.2
  refine ⟨hs.1, pairOpen_eq_punctured _ _ _ hs.1,
    pairGlobalSectionMap_bijective (CommRingCat.of (Localization.AtPrime Q)) _ _ hs.2.1 hs.2.2, ?_⟩
  intro G hfin hflat hlfp
  letI := hfin
  letI := hflat
  letI := hlfp
  letI := actualModularFiniteStageLocal_noetherian p hp h5 i Q
  refine ⟨atPrimeNativeCommGroupExtension
    (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier
    Q _ _ hs.2.1 hs.2.2 hs.1 G, ?_⟩
  exact atPrimeNativeGroupExtension_certificate
    (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier
    Q _ _ G.toGroupSchemeOver hs.2.1 hs.2.2 hs.1
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_exists_nativeCommGroupExtension
