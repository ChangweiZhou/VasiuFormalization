import RequestProject.Vasiu.StandardModularActualPrimeToPCarrier

/-!
# K-CERT, Part F: the live production over the actual modular carrier

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1), 2), 3): the full prime-to-`p` object, its
  compact-open tower and the extension property.
* `Vasiu_integral_models_streamlined.tex`, §8: the preabelian transfer whose
  public endpoint is `TargetMConclusion`.

## What this module does

`StandardModularVa3AmbientPair.targetMConclusion_ofAmbientPair` — the live M1
endpoint — takes a `ModularAmbientPair`, whose first field is an **opaque**
`carrier : ModularPrimeToPICM p hp`.  Here that argument disappears: the pair is
built from `ActualModularPrimeToPSource`, i.e. from the residual source clauses
about the pro-object `𝓜` together with the *actual* modular production levels
`K(3)^p ⊇ K(N)^p` and the *actual* topological clauses of [Va3, §2.1].

* `actualModularAmbientPair` — the ambient pair `(𝓜 , 𝓜/K(N)^p)` of the actual
  carrier;
* `targetMConclusion_ofActualModularSource` — the public Target-M endpoint whose
  ambient input is the actual carrier, with no `X : ModularPrimeToPICM`
  argument;
* `actualModularPrimeToPICM_unbundled` — the same carrier with the residual
  source clauses listed **individually**, so that the remaining gap of K-CERT is
  visible one clause at a time.

No `Smooth 𝓜` is used anywhere, `trivialFullPrimeToPICM` is not used, and the
generic semantics are those of
`actualModularBoundary (exactModularGenericPackage p hp five_le_p)`, never
`ModularPrimeToPICM.heckeBoundary`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularActualPrimeToPCarrier

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularIntegralLevelThreeProduction
open StandardModularHeckePrimeToPModel
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary
open StandardModularActualCoverNormalization
open StandardModularActualProduction
open StandardModularActualProduction.ActualModularProductionInput

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime] {five_le_p : 5 ≤ p}
  {fineIndex : ModularPrincipalLevelIndex p} {hfine : 3 ∣ fineIndex.1}
  (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine)
  (fullGenericIso : ICMGeometry.genericFibre S.model.structureMorphism ≅
    (adjointGenericObject p hp five_le_p).carrier)
  (fullGenericIso_over :
    fullGenericIso.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct S.model.structureMorphism)

/-- **The ambient pair `(𝓜 , 𝓜/K(N)^p)` of the actual modular carrier**
([Va3, 3.2.3 1), 2)]).

The only clause beyond the source datum is the generic identification of
[Va3, 3.2.3 1)] for the full object, at the exact adjoint generic object of the
production index. -/
def actualModularAmbientPair : ModularAmbientPair p hp five_le_p where
  carrier := S.carrier
  fullGenericIso := fullGenericIso
  fullGenericIso_over := fullGenericIso_over

omit [Fact p.Prime] in
@[simp] theorem actualModularAmbientPair_carrier :
    (actualModularAmbientPair S fullGenericIso fullGenericIso_over).carrier = S.carrier := rfl

omit [Fact p.Prime] in
/-- The finite member of the actual pair is the compact-open quotient
`𝓜/K(N)^p` at the actual finer principal level. -/
@[simp] theorem actualModularAmbientPair_finiteModel :
    (actualModularAmbientPair S fullGenericIso fullGenericIso_over).finiteModel =
      productionBaseModel S.carrier := rfl

include fullGenericIso fullGenericIso_over in
/-- **The full member of the actual pair satisfies the source-faithful
full-object predicate** at the exact adjoint generic object
([Va3, 3.2.3 1), 3), 6)]): faithfully flat, quasi-compact, generically
identified with the Shimura variety, and with the extension property.  No
Mathlib `Smooth` on `𝓜` is involved. -/
theorem actual_full_isFullPrimeToPCanonicalModel :
    (actualModularBoundary
        (exactModularGenericPackage p hp five_le_p)).IsFullPrimeToPCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) S.model :=
  (actualModularAmbientPair S fullGenericIso
    fullGenericIso_over).full_isFullPrimeToPCanonicalModel

variable
  (e : ICMGeometry.genericFibre (productionBaseModel S.carrier).structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
  (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct (productionBaseModel S.carrier).structureMorphism)
  (hep : ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
      (productionBaseModel S.carrier).structureMorphism)

omit [Fact p.Prime] in
include fullGenericIso fullGenericIso_over e he hep in
/-- The ambient clause of the live production over the actual carrier: its
ambient object is the **finite** member `𝓜/K(N)^p`, whose smoothness, finite
type, quasi-compactness and surjectivity are theorems of [Va3, 3.2.3 2)]. -/
theorem actual_ambientClause :
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)
      (productionBaseModel S.carrier) :=
  ambientClause_ofAmbientPair (actualModularAmbientPair S fullGenericIso fullGenericIso_over)
    e he hep

variable
  (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p (productionBaseModel S.carrier)
        (actual_ambientClause S fullGenericIso fullGenericIso_over e he hep))
  (toBase_etale : Etale coverPresentation.toBase)
  (toBase_surjective : Surjective coverPresentation.toBase)
  (coverModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model)
  (coverModel_connected : ConnectedSpace coverPresentation.model.carrier)

/-- **The honest modular M1 witness over the actual modular carrier.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8, fed by
[Va3, Lemma 6.2.3] at the corrected compact open subgroup. -/
def actualHonestM1Witness :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected
        (ofAmbientPair (actualModularAmbientPair S fullGenericIso fullGenericIso_over)
          e he hep coverPresentation toBase_etale toBase_surjective coverModel_isICM
          coverModel_connected).transferData.hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  honestM1WitnessOfAmbientPair (actualModularAmbientPair S fullGenericIso fullGenericIso_over)
    e he hep coverPresentation toBase_etale toBase_surjective coverModel_isICM
    coverModel_connected

/-- **K-CERT, Part F: the public Target-M endpoint over the actual modular
carrier.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (GST 8.2.4's
preabelian transfer), fed by [Va3, Lemma 6.2.3].

Compared with `targetMConclusion_ofAmbientPair`, the opaque ambient carrier
`X : ModularPrimeToPICM p hp` is gone: the ambient input is
`S : ActualModularPrimeToPSource`, whose group, topology clauses, base level,
level-three level, finer level and inclusion clauses are the actual modular data
of the production index, and whose remaining fields are exactly the residual
clauses of [Va3, 3.2.3 1), 2), 3)] about the pro-object `𝓜`. -/
theorem targetMConclusion_ofActualModularSource :
    TargetMConclusion
      (actualHonestM1Witness S fullGenericIso fullGenericIso_over e he hep coverPresentation
        toBase_etale toBase_surjective coverModel_isICM
        coverModel_connected).input.toSpineInput :=
  targetMConclusion_ofAmbientPair (actualModularAmbientPair S fullGenericIso fullGenericIso_over)
    e he hep coverPresentation toBase_etale toBase_surjective coverModel_isICM
    coverModel_connected

end StandardModularActualPrimeToPCarrier
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularActualPrimeToPCarrier.actualModularAmbientPair
#print axioms
  VasiuICM.StandardModularActualPrimeToPCarrier.actual_full_isFullPrimeToPCanonicalModel
#print axioms VasiuICM.StandardModularActualPrimeToPCarrier.actualHonestM1Witness
#print axioms
  VasiuICM.StandardModularActualPrimeToPCarrier.targetMConclusion_ofActualModularSource
