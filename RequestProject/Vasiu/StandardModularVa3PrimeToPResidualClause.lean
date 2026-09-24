import RequestProject.Vasiu.StandardModularVa3PrimeToPFullProduction

/-!
# The precise residual clause of the finite-level modular production

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3 1): the generic fibre of the integral model is
  the generic Shimura variety of the index — the generic identification.
* `Va3_src/Va3_2003.tex`, §3.2.3 2): the compact-open quotients `𝓜/H^p` are
  smooth of finite type over `O_(v)`, with finite étale transitions.
* `Va3_src/Va3_2003.tex`, §3.2.3 3): the extension property.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover model `𝓜₁ ⟶ 𝓜`.

## What this module does

`StandardModularVa3PrimeToPProduction.ofPrimeToP` builds the modular production
datum over the source-faithful prime-to-`p` Hecke carrier
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM`, retaining one clause
about the ambient model, namely the whole predicate
`ICMGeometry.IsIntegralCanonicalModel` for the finite level `𝓜/H^p_fine`.  That
predicate bundles four conditions, and three of them are *not* residual at all
over the carrier:

* `smooth` is `productionBaseModel_smooth` ([Va3, 3.2.3 2)]);
* `surjective` is `productionBaseModel_surjective`, proved here: the projection
  `𝓜 ⟶ 𝓜/H^p_fine` composed with the structure morphism of the level is the
  structure morphism of `𝓜`, which is surjective by the carrier's clause
  `model_surjective`;
* quasi-compactness, which Va3 6.2.3 needs of its ambient model, is
  `productionBaseModel_quasiCompact`.

What genuinely remains is therefore exactly two source items, and this module
exposes only those:

* the **generic identification** `e`, `he` of [Va3, 3.2.3 1)] — the generic
  fibre of `𝓜/H^p_fine` is the exact adjoint generic Shimura object of the
  production index, as a `K`-scheme;
* the **extension property** `hep` of that finite level at the smooth test class
  ([Va3, 3.2.3 3)] read at a finite level and restricted to smooth test schemes;
  the source puts the extension property on the full object only, so this is not
  a source clause — audit item 2a).

`baseModel_isICM_of_genericIso_of_extensionProperty` reassembles the retained
clause from those two, and `honestM1WitnessCorrectedResidual` /
`targetMConclusion_ofPrimeToPResidual` are the honest M1 witness and the public
Target-M endpoint with the retained clause replaced by them.  Nothing else
about the ambient model is assumed.

The price of the *finite-level* choice is recorded, unchanged, in
`StandardModularVa3PrimeToPLevelAudit`: at the level-three level the extension
property `hep` is refutable, so it is a statement about a strictly finer
prime-to-`p` level.  On the **full** object the same clause is a theorem
(`ModularPrimeToPICM.model_extensionProperty`) and it is Mathlib smoothness
that becomes unavailable; the two routes and their exact prices are compared in
`StandardModularVa3PrimeToPFullProduction`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularActualCoverNormalization
open StandardModularHeckePrimeToPModel

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

omit [Fact p.Prime] in
/-- **The production's base model is surjective over `Spec O_(v)`**, as a
theorem of the strong prime-to-`p` carrier.

Informal source: [Va3, 3.2.3 1)] for the full object `𝓜`.  The projection
`𝓜 ⟶ 𝓜/H^p_fine` followed by the structure morphism of the finite level is the
structure morphism of `𝓜` (`FiniteLevelQuotient.proj_structMor`), and that is
surjective by the carrier's clause `model_surjective`; surjectivity of a
composite passes to its second factor. -/
theorem productionBaseModel_surjective (X : ModularPrimeToPICM p hp) :
    Surjective (productionBaseModel X).structureMorphism := by
  haveI hcomp : Surjective
      ((X.levels X.fineLevel).proj ≫ (X.levels X.fineLevel).structMor) := by
    rw [FiniteLevel.FiniteLevelQuotient.proj_structMor]
    exact X.model_surjective
  exact Surjective.of_comp (X.levels X.fineLevel).proj (X.levels X.fineLevel).structMor

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p}

omit [Fact p.Prime] in
/-- **The retained ambient clause of the finite-level production, reduced to
its two genuinely residual ingredients.**

Informal source: [Va3, 3.2.3 1), 2), 3)].  Over the source-faithful carrier the
clause `baseModel_isICM` of `ofPrimeToP` needs exactly

* `e`, `he`: the generic identification of the finite level `𝓜/H^p_fine` with
  the exact adjoint generic object of the production index, over `Spec K` —
  the source's own clause [Va3, 3.2.3 1)]; and
* `hep`: the smooth-test-class extension property of that finite level —
  [Va3, 3.2.3 3)] read at a finite level (not a source clause; audit item 2a).

Smoothness and surjectivity are theorems of the carrier
(`productionBaseModel_smooth`, `productionBaseModel_surjective`), and so is the
quasi-compactness Va3 6.2.3 asks of the ambient model
(`productionBaseModel_quasiCompact`). -/
theorem baseModel_isICM_of_genericIso_of_extensionProperty (X : ModularPrimeToPICM p hp)
    (e : ICMGeometry.genericFibre (productionBaseModel X).structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
    (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct (productionBaseModel X).structureMorphism)
    (hep : ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
      (productionBaseModel X).structureMorphism) :
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)
      (productionBaseModel X) := by
  have hT : (adjointGenericObject p hp five_le_p).testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing) :=
    (actualModularBoundary
      (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety_testClass _ _ _ _ _
  refine ⟨e, ⟨productionBaseModel_smooth X, productionBaseModel_surjective X, he, ?_⟩⟩
  rw [hT]
  exact hep

variable (X : ModularPrimeToPICM p hp)
variable (e : ICMGeometry.genericFibre (productionBaseModel X).structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
variable (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct (productionBaseModel X).structureMorphism)
variable (hep : ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
      (productionBaseModel X).structureMorphism)
variable (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p (productionBaseModel X)
        (baseModel_isICM_of_genericIso_of_extensionProperty X e he hep))
variable (toBase_etale : Etale coverPresentation.toBase)
    (toBase_surjective : Surjective coverPresentation.toBase)
variable (coverModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model)
variable (coverModel_connected : ConnectedSpace coverPresentation.model.carrier)

/-- **The honest modular M1 witness over the strong prime-to-`p` carrier, with
the retained ambient clause replaced by its two residual ingredients.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (the transfer
proposition), fed by [Va3, Lemma 6.2.3] at the corrected compact open subgroup
`H₀⁺ = ⟨K(3), δ⟩`.

The arguments are exactly: the source-faithful carrier `X`; the generic
identification `e`, `he` of [Va3, 3.2.3 1)]; the extension property `hep` of
[Va3, 3.2.3 3)] for the production's finite level; and [Va3, 6.1.2] for the
Hodge cover.  No wiring bundle, no corrected-Hecke bundle, no tower-nonconstancy
input, no production package, and no ambient smoothness, surjectivity or
quasi-compactness assumption. -/
def honestM1WitnessCorrectedResidual :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected
        (ofPrimeToP X (baseModel_isICM_of_genericIso_of_extensionProperty X e he hep)
          coverPresentation toBase_etale toBase_surjective coverModel_isICM
          coverModel_connected).transferData.hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  honestM1WitnessCorrected X (baseModel_isICM_of_genericIso_of_extensionProperty X e he hep)
    coverPresentation toBase_etale toBase_surjective coverModel_isICM coverModel_connected

/-- **The public M1 endpoint over the residual boundary.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (GST 8.2.4's
preabelian transfer), whose anti-vacuity certificate is `HonestM1Witness`.

The witness fed to the public theorem `VasiuICM.actualTargetMSpine` is
`honestM1WitnessCorrectedResidual`. -/
theorem targetMConclusion_ofPrimeToPResidual :
    TargetMConclusion
      (honestM1WitnessCorrectedResidual X e he hep coverPresentation toBase_etale
        toBase_surjective coverModel_isICM coverModel_connected).input.toSpineInput :=
  actualTargetMSpine _

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularActualProduction.productionBaseModel_surjective
#print axioms VasiuICM.StandardModularActualProduction.ActualModularProductionInput.ofPrimeToP
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseModel_isICM_of_genericIso_of_extensionProperty
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.honestM1WitnessCorrectedResidual
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetMConclusion_ofPrimeToPResidual
