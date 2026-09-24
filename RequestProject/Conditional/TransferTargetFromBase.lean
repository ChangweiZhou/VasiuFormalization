import RequestProject.Conditional.TransferCoverFromBase
import RequestProject.Conditional.AllLevelCoverBaseChange

/-!
# The extension-property half of the corrected transfer theorem is a theorem of the base

Informal source references.

* `GST_src/ST.tex`, §8.2.4: `M₂` is (an open and closed piece of) the normalization of
  `M_{O_(v₂)}` in `Sh(G₂,X₂)/H_{2p}`.
* `Va3_src/Va3_2003.tex`, 3.2.3.1 5) and 3.2.3.3: the extension property passes to
  normalizations and to extensions of scalars.
* `Va3_src/Va3_2003.tex`, 3.2.3 2), 3): the extension property lives on the all-level
  object.

The corrected transfer theorem (`Va3Lemma623SourceFaithfulTransferTheorem`) concludes that the
target model `M₂ = D.targetNormalizationModel g` is the finite level of an integral canonical
model: a smooth finite-level model **and** an all-level cover with the extension property.
`M₂` is, by construction, the relative normalization of `M_{O_(v₂)}` in the target generic
Shimura variety (`targetNormalization_isNormalization`).  So its all-level clause follows from
the base model's:

1. `M_{O_(v)}` has an all-level cover with the extension property (the corrected base clause);
2. so does `M_{O_(v₂)}` (`ICMGeometry.hasAllLevelCoverWithEP_baseChange`, using the data's
   cartesian base square and the restriction of test schemes `hrestrict`);
3. so does its normalization `M₂` (`NormalizationLifting.hasAllLevelCoverWithEP_of_isNormalizationOfIn`).

Consequently the corrected transfer theorem reduces to its **geometric** content
(`Va3Lemma623SourceFaithfulTransferTheorem.ofGeometry`): the open immersion `U → M_{O_(v₂)}`,
the pro-étale cover `M₂ → U`, and the finite-level geometry of `M₂` (smooth, surjective,
generic identification).  None of the extension properties of finite levels that the old
chain uses (`baseModel_isICM`, `coverModel_isICM`, `Va3CompactQuotientExtensionPropertyDescent`)
is needed for the extension-property clause.

The one hypothesis on the test class is generic normality, proved for the smooth test class
over an integrally closed domain; for the actual modular boundary it holds at every prime
(`StandardModularActualGenericBoundary.actualModularBoundary_isGenericallyNormal`).
-/

noncomputable section

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

namespace CorrectedPreabelianTransferData

variable {B : ModelGeometryBoundary.{v} S} (D : CorrectedPreabelianTransferData p hp S Lb B)

/-- **The corrected clause over the target prime.**  An all-level cover with the extension
property over `M` gives one over `M_{O_(v₂)}`. -/
theorem baseModelOverTargetPrime_hasAllLevelCoverWithEP
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hbase : ICMGeometry.HasAllLevelCoverWithEP D.baseGenericShimuraVariety.testClass
      D.baseModel.structureMorphism) :
    ICMGeometry.HasAllLevelCoverWithEP D.targetGenericShimuraVariety.testClass
      D.baseModelOverTargetPrime.structureMorphism := by
  change ICMGeometry.HasAllLevelCoverWithEP _
    (ICMBaseChange.baseChangeStruct D.arithmeticBaseMap D.baseModel.structureMorphism)
  exact ICMGeometry.hasAllLevelCoverWithEP_baseChange D.arithmeticBaseMap
    D.arithmeticBaseMap_cartesian hrestrict hbase

/-- **The corrected clause of the target model.**  The target normalization model has an
all-level cover with the extension property, from the base model's corrected clause alone. -/
theorem targetNormalizationModel_hasAllLevelCoverWithEP
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier)
    (hT : NormalizationLifting.IsGenericallyNormalTestClass
      (B.healthyRegularTestClass (S.reflexField D.targetDatum) D.targetPrime))
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hbase : ICMGeometry.HasAllLevelCoverWithEP D.baseGenericShimuraVariety.testClass
      D.baseModel.structureMorphism) :
    ICMGeometry.HasAllLevelCoverWithEP D.targetGenericShimuraVariety.testClass
      (D.targetNormalizationModel g).structureMorphism := by
  have hT' : NormalizationLifting.IsGenericallyNormalTestClass
      D.targetGenericShimuraVariety.testClass := by
    change NormalizationLifting.IsGenericallyNormalTestClass
      (B.genericShimuraVariety D.targetGroup D.targetFiniteAdelicLevel D.targetDatum
        (S.reflexField D.targetDatum) D.targetPrime).testClass
    rw [B.genericShimuraVariety_testClass]
    exact hT
  exact NormalizationLifting.hasAllLevelCoverWithEP_of_isNormalizationOfIn hT' g.hom
    (D.targetNormalization_isNormalization g) rfl
    (D.baseModelOverTargetPrime_hasAllLevelCoverWithEP hrestrict hbase)

end CorrectedPreabelianTransferData

/-- **The corrected Va3 6.2.3 transfer theorem from its geometric content.**

The extension-property clause of the conclusion is supplied by
`targetNormalizationModel_hasAllLevelCoverWithEP` from the base model's corrected clause.
What remains to be proved is geometry only: the open immersion, the pro-étale cover and the
finite-level model structure of `M₂`. -/
def Va3Lemma623SourceFaithfulTransferTheorem.ofGeometry {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hT : NormalizationLifting.IsGenericallyNormalTestClass
      (B.healthyRegularTestClass (S.reflexField D.targetDatum) D.targetPrime))
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hbase : ICMGeometry.HasAllLevelCoverWithEP D.baseGenericShimuraVariety.testClass
      D.baseModel.structureMorphism)
    (geometry :
      ProEtale.IsVasiuProEtaleCover D.coverNormalization →
      S.reflexField D.hodgeCover.coverDatum = S.reflexField D.hodgeCover.adjointDatum →
      (S.reflexField D.hodgeCover.adjointDatum).field ≤ (S.reflexField D.targetDatum).field →
      D.coverDerivedIdentification.IsIsomorphism →
      AffineGroupHopf.Hom.IsCentralIsogeny D.derivedIsogeny →
      ∃ (U : Scheme.{0})
        (i : U ⟶ D.baseModelOverTargetPrime.carrier)
        (n : (D.targetNormalizationModel
          (D.targetGenericToBaseChange D.targetGenericFunctoriality)).carrier ⟶ U),
        IsOpenImmersion i ∧ ProEtale.IsVasiuProEtaleCover n ∧
          n ≫ i = D.targetNormalizationMorphism
            (D.targetGenericToBaseChange D.targetGenericFunctoriality) ∧
          B.IsFiniteLevelModel D.targetGroup
            D.targetFiniteAdelicLevel D.targetDatum
            (S.reflexField D.targetDatum) D.targetPrime
            (D.targetNormalizationModel
              (D.targetGenericToBaseChange D.targetGenericFunctoriality))) :
    Va3Lemma623SourceFaithfulTransferTheorem D where
  apply_theorem := fun h₁ h₂ h₃ h₄ h₅ => by
    obtain ⟨U, i, n, hopen, hpro, hfactor, hmodel⟩ := geometry h₁ h₂ h₃ h₄ h₅
    exact ⟨U, i, n, hopen, hpro, hfactor, hmodel,
      D.targetNormalizationModel_hasAllLevelCoverWithEP _ hT hrestrict hbase⟩

/-- **GST §8.2.4 with the corrected conclusion, from geometry and the corrected base
clause.** -/
theorem gst_8_2_4_preabelian_transfer_sourceFaithful_of_geometry
    {B : ModelGeometryBoundary.{v} S} (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hT : NormalizationLifting.IsGenericallyNormalTestClass
      (B.healthyRegularTestClass (S.reflexField D.targetDatum) D.targetPrime))
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hbase : ICMGeometry.HasAllLevelCoverWithEP D.baseGenericShimuraVariety.testClass
      D.baseModel.structureMorphism)
    (geometry :
      ProEtale.IsVasiuProEtaleCover D.coverNormalization →
      S.reflexField D.hodgeCover.coverDatum = S.reflexField D.hodgeCover.adjointDatum →
      (S.reflexField D.hodgeCover.adjointDatum).field ≤ (S.reflexField D.targetDatum).field →
      D.coverDerivedIdentification.IsIsomorphism →
      AffineGroupHopf.Hom.IsCentralIsogeny D.derivedIsogeny →
      ∃ (U : Scheme.{0})
        (i : U ⟶ D.baseModelOverTargetPrime.carrier)
        (n : (D.targetNormalizationModel
          (D.targetGenericToBaseChange D.targetGenericFunctoriality)).carrier ⟶ U),
        IsOpenImmersion i ∧ ProEtale.IsVasiuProEtaleCover n ∧
          n ≫ i = D.targetNormalizationMorphism
            (D.targetGenericToBaseChange D.targetGenericFunctoriality) ∧
          B.IsFiniteLevelModel D.targetGroup
            D.targetFiniteAdelicLevel D.targetDatum
            (S.reflexField D.targetDatum) D.targetPrime
            (D.targetNormalizationModel
              (D.targetGenericToBaseChange D.targetGenericFunctoriality))) :
    (S.reflexField D.hodgeCover.coverDatum).field ≤ (S.reflexField D.targetDatum).field ∧
      ∃ (M₂ : IntegralModelScheme D.targetPrime.localRing) (U : Scheme.{0})
        (i : U ⟶ D.baseModelOverTargetPrime.carrier) (n : M₂.carrier ⟶ U)
        (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
          D.baseModelOverTargetPrime.carrier),
        IsOpenImmersion i ∧ IsClosedImmersion i ∧
          ProEtale.IsVasiuProEtaleCover n ∧
          SchemeNormalization.IsNormalizationOfIn g.hom (n ≫ i) ∧
          B.IsFiniteLevelOfICM D.targetGroup
            D.targetFiniteAdelicLevel D.targetDatum
            (S.reflexField D.targetDatum) D.targetPrime M₂ :=
  gst_8_2_4_preabelian_transfer_sourceFaithful D
    (Va3Lemma623SourceFaithfulTransferTheorem.ofGeometry D hT hrestrict hbase geometry)

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.CorrectedPreabelianTransferData.targetNormalizationModel_hasAllLevelCoverWithEP
#print axioms VasiuICM.gst_8_2_4_preabelian_transfer_sourceFaithful_of_geometry
