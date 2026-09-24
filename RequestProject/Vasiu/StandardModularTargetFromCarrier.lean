import RequestProject.Vasiu.StandardModularAllLevelCover
import RequestProject.Vasiu.StandardModularVa3PrimeToPProduction
import RequestProject.Vasiu.StandardModularCoverFromBase
import RequestProject.Conditional.TransferTargetFromBase

/-!
# The extension-property content of the modular Target-M conclusion comes from the carrier

Informal source references: `Va3_src/Va3_2003.tex`, 3.2.3 2), 3), 3.2.3.1 5), 6.2.3;
`GST_src/ST.tex`, §8.2.4.

For the carrier-based modular production `StandardModularActualProduction.ofPrimeToP X …`,
whose base model is the finite level `𝓜/K(N)^p` of the carrier `X`:

* the corrected base clause (an all-level cover with the extension property) is the carrier's
  own `fineLevelAllLevelCover X` — the pro-étale projection `𝓜 → 𝓜/K(N)^p` and the extension
  property of `𝓜`, both carrier theorems;
* the actual modular boundary's test class is generically normal
  (`actualModularBoundary_isGenericallyNormal`);
* hence the corrected Va3 6.2.3 transfer theorem for the production's transfer datum follows
  from its **geometric** content and the test-class restriction `hrestrict` alone
  (`ofPrimeToP_sourceFaithfulTransfer`).

So the only extension-property input of the corrected modular transfer is the carrier's
level-wise extension clause (the smooth-test-class restriction of [Va3, 3.2.3 3)]).  The
production's parameters `baseModel_isICM` and `coverModel_isICM` (old single-object
predicates, false for real data) still appear because the production's cover presentation is
typed against them; they are not used for the extension-property clause.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularActualCoverNormalization
open StandardModularHeckePrimeToPModel ActualModularProductionInput

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime] {five_le_p : 5 ≤ p}

variable (X : ModularPrimeToPICM p hp)
variable (baseModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) (productionBaseModel X))
variable (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p (productionBaseModel X) baseModel_isICM)
variable (toBase_etale : Etale coverPresentation.toBase)
    (toBase_surjective : Surjective coverPresentation.toBase)
variable (coverModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model)
variable (coverModel_connected : ConnectedSpace coverPresentation.model.carrier)

omit [Fact p.Prime] in
/-- **The corrected base clause of the carrier-based production is a carrier theorem**: its
base model `𝓜/K(N)^p` has the all-level cover `𝓜` with the extension property. -/
theorem ofPrimeToP_base_hasAllLevelCoverWithEP :
    ICMGeometry.HasAllLevelCoverWithEP
      (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).transferData.baseGenericShimuraVariety.testClass
      (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).transferData.baseModel.structureMorphism := by
  rw [ModelGeometryBoundary.genericShimuraVariety_testClass]
  exact ⟨fineLevelAllLevelCover X⟩

omit [Fact p.Prime] in
/-- **The corrected modular transfer theorem from geometry.**  For the carrier-based
production, `Va3Lemma623SourceFaithfulTransferTheorem` follows from the geometric content of
Va3 6.2.3 (open immersion, pro-étale cover, finite-level model structure of the target) and
the test-class restriction; its extension-property clause is supplied by the carrier. -/
def ofPrimeToP_sourceFaithfulTransfer
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme
        (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
          coverModel_isICM coverModel_connected).transferData.targetPrime.localRing),
      (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
          coverModel_isICM coverModel_connected).transferData.targetGenericShimuraVariety.testClass.IsHealthyRegular
          fY →
        (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
          coverModel_isICM coverModel_connected).transferData.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
            coverModel_isICM coverModel_connected).transferData.arithmeticBaseMap.baseMap))
    (geometry :
      let D := (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).transferData
      ProEtale.IsVasiuProEtaleCover D.coverNormalization →
      boundary.reflexField D.hodgeCover.coverDatum =
        boundary.reflexField D.hodgeCover.adjointDatum →
      (boundary.reflexField D.hodgeCover.adjointDatum).field ≤
        (boundary.reflexField D.targetDatum).field →
      D.coverDerivedIdentification.IsIsomorphism →
      AffineGroupHopf.Hom.IsCentralIsogeny D.derivedIsogeny →
      ∃ (U : Scheme.{0})
        (i : U ⟶ D.baseModelOverTargetPrime.carrier)
        (n : (D.targetNormalizationModel
          (D.targetGenericToBaseChange D.targetGenericFunctoriality)).carrier ⟶ U),
        IsOpenImmersion i ∧ ProEtale.IsVasiuProEtaleCover n ∧
          n ≫ i = D.targetNormalizationMorphism
            (D.targetGenericToBaseChange D.targetGenericFunctoriality) ∧
          (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsFiniteLevelModel
            D.targetGroup D.targetFiniteAdelicLevel D.targetDatum
            (boundary.reflexField D.targetDatum) D.targetPrime
            (D.targetNormalizationModel
              (D.targetGenericToBaseChange D.targetGenericFunctoriality))) :
    Va3Lemma623SourceFaithfulTransferTheorem
      (ofPrimeToP X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).transferData :=
  Va3Lemma623SourceFaithfulTransferTheorem.ofGeometry _
    (actualModularBoundary_isGenericallyNormal _ _ _) hrestrict
    (ofPrimeToP_base_hasAllLevelCoverWithEP X baseModel_isICM coverPresentation toBase_etale
      toBase_surjective coverModel_isICM coverModel_connected)
    geometry

end StandardModularActualProduction
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularActualProduction.ofPrimeToP_base_hasAllLevelCoverWithEP
#print axioms VasiuICM.StandardModularActualProduction.ofPrimeToP_sourceFaithfulTransfer
