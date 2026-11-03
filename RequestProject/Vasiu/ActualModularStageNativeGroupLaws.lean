import RequestProject.Reuse.AtPrimeNativeGroupCommutativity
import RequestProject.Reuse.AtPrimeNativeGroupAssociativity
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

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStage_exists_nativeGroupLaws"
/-- SAME canonical native Spec operations satisfy the two unit and two inverse laws; commutativity only follows from original commutativity. Associativity uses the produced original triple-source comparison; no extended group record is packaged. -/
theorem actualModularStage_exists_nativeGroupLaws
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
      ∀ (G : GroupSchemeOver (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).toScheme),
        IsFinite G.hom → Flat G.hom → LocallyOfFinitePresentation G.hom →
        let s := nativeGlobalSpecMap (CommRingCat.of (Localization.AtPrime Q)) (G.hom ≫ (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).ι)
        ∃ (one : Spec (CommRingCat.of (Localization.AtPrime Q)) ⟶ Spec Γ(G.carrier,⊤))
          (inv : Spec Γ(G.carrier,⊤) ⟶ Spec Γ(G.carrier,⊤))
          (mul : CategoryTheory.Limits.pullback s s ⟶ Spec Γ(G.carrier,⊤)),
          ∃ (hu : one ≫ s = 𝟙 _) (hi : inv ≫ s = s)
            (hmul : mul ≫ s = pullback.fst s s ≫ s),
          (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y).ι ≫ one = G.one ≫ G.carrier.toSpecΓ ∧
          G.carrier.toSpecΓ ≫ inv = G.inv ≫ G.carrier.toSpecΓ ∧
          atPrimeNativeProductToGlobal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q (p : Localization.AtPrime Q) y G.hom ≫ mul = G.mul ≫ G.carrier.toSpecΓ ∧
          oneSectionLift s one hu ≫ mul = 𝟙 _ ∧
          sectionOneLift s one hu ≫ mul = 𝟙 _ ∧
          invLeftLift s inv hi ≫ mul = s ≫ one ∧
          invRightLift s inv hi ≫ mul = s ≫ one ∧
          mulFirstTwo s mul hmul ≫ mul = mulLastTwo s mul hmul ≫ mul ∧
          ((pullbackSymmetry G.hom G.hom).hom ≫ G.mul = G.mul →
            (pullbackSymmetry s s).hom ≫ mul = mul) := by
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
  refine ⟨atPrimeNativeGroupOne (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2,
    atPrimeNativeGroupInv (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G,
    atPrimeNativeGroupMul (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2 hs.1, ?_⟩
  refine ⟨atPrimeNativeGroupOne_over (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2,
    atPrimeNativeGroupInv_over (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G,
    atPrimeNativeGroupMul_over (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2 hs.1,
    atPrimeNativeGroupOne_restriction (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2,
    atPrimeNativeGroupInv_restriction (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G,
    atPrimeNativeGroupMul_restriction (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2 hs.1,
    atPrimeNativeGroup_one_mul (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2 hs.1,
    atPrimeNativeGroup_mul_one (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2 hs.1,
    atPrimeNativeGroup_inv_mul_cancel (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2 hs.1,
    atPrimeNativeGroup_mul_inv_cancel (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2 hs.1,
    atPrimeNativeGroup_mul_assoc (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _ G hs.2.1 hs.2.2 hs.1, ?_⟩
  intro hcomm
  exact atPrimeNativeGroup_mul_comm (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier Q _ _
    ({ toGroupSchemeOver := G, mul_comm := hcomm } : CommGroupSchemeOver _) hs.2.1 hs.2.2 hs.1

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_exists_nativeGroupLaws
