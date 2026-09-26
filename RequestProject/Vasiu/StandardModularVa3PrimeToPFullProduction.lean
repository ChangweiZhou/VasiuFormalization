import RequestProject.Vasiu.StandardModularVa3PrimeToPProduction
import RequestProject.Conditional.FullPrimeToPQuasiCompact
import RequestProject.Conditional.FullPrimeToPFinitePresentation

/-!
# The modular production over the **full** prime-to-`p` model

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3 1), 2): the integral canonical model is the
  full prime-to-`p` object `𝓜`, with its `G^{ad}(𝔸_f^p)`-action, its finite-level
  quotients `𝓜/H^p` (smooth of finite type over `O_(v)` below the base level
  `H₀`, with finite étale transitions) and the projective-limit identification
  `𝓜 = lim_{H^p} 𝓜/H^p`.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover model `𝓜₁ ⟶ 𝓜`.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the component step, whose ambient model
  is that same `𝓜` and which requires it to be quasi-compact over `O_(v)`.

## What this module does

`StandardModularVa3PrimeToPProduction.ofPrimeToP` obtains the quasi-compactness
required by Va3 6.2.3 by taking the **finite level** `𝓜/H^p_fine` as the base
model of the production.  That shortcut is expensive: the retained clause
`baseModel_isICM` is then the integral-canonical-model property of a finite
level, which `StandardModularVa3PrimeToPLevelAudit` shows is *refutable* at the
level-three level and is not implied by any clause of the carrier at a finer
level (`StandardModularVa3PrimeToPLevelAudit.not_icm_at_two_comparable_levels`:
two comparable finite levels can never both satisfy it compatibly with the
transition).

This module removes the *reason* for that shortcut.  Over the source-faithful
carrier `ModularPrimeToPICM`:

* `ModularPrimeToPICM.quasiCompact_model` — the **full** model `𝓜` is
  quasi-compact over `Spec O_(v)`.  This is a theorem, not an assumption, and no
  finite level replaces `𝓜`: it is the inverse-limit theorem
  `FullHeckeICM.FullPrimeToPICM.quasiCompact_model` applied to the carrier —
  the levels below `H₀` are of finite type, the transitions between them are
  finite hence affine, and `𝓜` is their projective limit
  ([Va3, 3.2.3 2)], both halves).
* `ofPrimeToPFull` — the modular production datum whose base model is the full
  `𝓜` and whose compact-open tower is the carrier's own tower
  `ModularPrimeToPICM.baseTower`;
* `ofPrimeToPFull_baseModel_quasiCompact` — Va3 6.2.3's quasi-compactness
  clause over that datum, supplied by `quasiCompact_model`;
* `baseTower_isNonconstant_full`, `honestM1WitnessCorrectedFull`,
  `targetMConclusion_ofPrimeToPFull` — the honest M1 witness and the public
  Target-M endpoint over the full-model production.

## Exact status of the remaining clause

Both production routes still consume one clause about the base model, namely
`ICMGeometry.IsIntegralCanonicalModel` at the actual adjoint generic object, and
the two routes are conditional in **different** ways:

* at a finite level `𝓜/H^p`, the clause contains the extension property of that
  finite level, which is the statement the source does *not* make and which the
  repository refutes at the level-three level;
* at the full model `𝓜`, the extension property is a theorem
  (`ModularPrimeToPICM.model_extensionProperty`, from the projective-limit and
  level-wise extension clauses), and what remains unsupplied is Mathlib's
  `AlgebraicGeometry.Smooth` for `𝓜` — which includes local finite
  presentation, a property [Va3, 3.2.3 2)] attaches to the finite quotients and
  not to their limit.  The isolated carrier for that strengthening is
  `ModularSmoothPrimeToPICM`; `ofPrimeToPFullSmooth` is the production over it,
  so the whole strengthening is visible in one type.

Neither route is therefore closed, and nothing here asserts that it is.  What
*is* closed is the quasi-compactness clause of Va3 6.2.3 for the full model.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularHeckePrimeToPModel

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics FiniteLevel

namespace ModularPrimeToPICM

variable {p : ℕ} {hp : p.Prime} (X : ModularPrimeToPICM p hp)

/-- **The full prime-to-`p` modular model is quasi-compact over `Spec O_(v)`**
([Va3, 3.2.3 2)]).

This is Va3 6.2.3's quasi-compactness requirement for the ambient model, proved
for the **full** object rather than obtained by replacing it with a finite
level: the compact open levels below `H₀` are of finite type over `O_(v)`, the
transitions between them are finite (hence affine) morphisms, and `𝓜` is the
projective limit of that system, so the inverse-limit theorem
`AlgebraicGeometry.Scheme.compactSpace_of_isLimit` applies through
`FullHeckeICM.FullPrimeToPICM.quasiCompact_model`. -/
theorem quasiCompact_model : QuasiCompact X.model.structureMorphism :=
  letI := X.topGroup
  FullHeckeICM.FullPrimeToPICM.quasiCompact_model X.toFull

/-- **The full prime-to-`p` modular model is a quasi-compact scheme.** -/
theorem compactSpace_model : CompactSpace X.model.carrier :=
  letI := X.topGroup
  FullHeckeICM.FullPrimeToPICM.compactSpace_model X.toFull

end ModularPrimeToPICM

end StandardModularHeckePrimeToPModel

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularActualCoverNormalization
open StandardModularHeckePrimeToPModel

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p}

/-- The exact adjoint generic Shimura object of the production index: the object
that the base model's generic fibre has to be identified with in
[Va3, 3.2.3 1)]. -/
abbrev adjointGenericObject (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp) :=
  (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
    ModularCurveShimura.adjointGroup
    (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p))
    (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)

/-- **The integral-canonical-model clause for the full model, reduced to its two
unsupplied ingredients.**

Informal source: [Va3, 3.2.3 1), 3), 6)].  Over the source-faithful carrier the
clause `baseModel_isICM` of the full-model production needs exactly

* `hsm`: Mathlib's `Smooth` for `𝓜 ⟶ Spec O_(v)` — a **strengthening of the
  source**, since [Va3, 3.2.3 2)] attaches smoothness of finite type to the
  quotients `𝓜/H^p` and not to their projective limit; and
* `e`, `he`: the generic-fibre identification `𝓜_K ≅ Sh` with the exact adjoint
  generic object of the production index, over `Spec K` — which is the source's
  own clause [Va3, 3.2.3 1)].

Everything else is already a theorem of the carrier: surjectivity
(`model_surjective`) and the extension property
(`ModularPrimeToPICM.model_extensionProperty`, itself derived from the
projective-limit and level-wise extension clauses).  Quasi-compactness, which
Va3 6.2.3 needs of the ambient model, is `quasiCompact_model`. -/
theorem baseModel_isICM_full_of_smooth_of_genericIso (X : ModularPrimeToPICM p hp)
    (hsm : Smooth X.model.structureMorphism)
    (e : ICMGeometry.genericFibre X.model.structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
    (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct X.model.structureMorphism) :
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model := by
  have hT : (adjointGenericObject p hp five_le_p).testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing) :=
    (actualModularBoundary
      (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety_testClass _ _ _ _ _
  refine ⟨e, ⟨hsm, X.model_surjective, he, ?_⟩⟩
  rw [hT]
  exact X.model_extensionProperty

/-- **The full-model clause is refutable when the prime-to-`p` Hecke action is
non-discrete.**

Informal source: [Va3, 3.2.3 1), 2), 6)].  The hypothesis says that no compact
open level acts trivially on `𝓜` — the source's picture of the tower, in which
finer levels keep separating points.  Under it the full object is not
Mathlib-smooth (`FullHeckeICM.FullPrimeToPICM.not_smooth_model`, from the
retract consequence of local finite presentation along the limit presentation),
and `ICMGeometry.IsIntegralCanonicalModel` — whose `smooth` field is Mathlib's —
cannot hold for it.

So the full-model production route cannot be closed by supplying `hsm` in
`baseModel_isICM_full_of_smooth_of_genericIso`: the repair that the two routes
together point to is a base-model clause of the production stated with the
source's own `FullHeckeICM.FullPrimeToPICM`, in which smoothness of finite type
is attached to the quotients `𝓜/H^p`, rather than with the finite-level
predicate `ICMGeometry.IsIntegralCanonicalModel`. -/
theorem not_baseModel_isICM_full_of_action_nondiscrete (X : ModularPrimeToPICM p hp)
    (hne : ∀ H : CompactOpenSubgroup (primeToPGroup p hp),
      H.toSubgroup ≤ X.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (X.action h).toHom ≠ 𝟙 X.model.carrier) :
    ¬ (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model := by
  letI := X.topGroup
  rintro ⟨e, he⟩
  exact FullHeckeICM.FullPrimeToPICM.not_smooth_model X.toFull hne he.smooth

/-- **The modular production datum over the full prime-to-`p` model.**

The base integral model is Va3's own `𝓜` ([Va3, 3.2.3 1)]), not one of its
finite-level quotients, and the compact-open tower is the carrier's own tower of
levels below `H₀` ([Va3, 3.2.3 2)]).  The arguments are the genuine source
clauses that the carrier does not contain: the integral-canonical-model property
at the *exact* adjoint generic object and [Va3, 6.1.2] for the Hodge cover
`𝓜₁ ⟶ 𝓜`. -/
def ofPrimeToPFull (X : ModularPrimeToPICM p hp)
    (baseModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model)
    (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p X.model baseModel_isICM)
    (toBase_etale : Etale coverPresentation.toBase)
    (toBase_surjective : Surjective coverPresentation.toBase)
    (coverModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model)
    (coverModel_connected : ConnectedSpace coverPresentation.model.carrier) :
    _root_.VasiuICM.StandardModularActualProduction.ActualModularProductionInput p hp five_le_p where
  baseModel := X.model
  baseGenericIso := Classical.choose baseModel_isICM
  baseModel_isSmoothIntegralModel :=
    (Classical.choose_spec baseModel_isICM).toIsSmoothIntegralModel
  baseModel_allLevelEP := ⟨ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (Classical.choose_spec baseModel_isICM).extensionProperty⟩
  baseModel_quasiCompact := X.quasiCompact_model
  baseTower := X.baseTower
  coverPresentation := coverPresentation
  toBase_etale := toBase_etale
  toBase_surjective := toBase_surjective
  coverGenericIso := Classical.choose coverModel_isICM
  coverModel_isSmoothIntegralModel :=
    (Classical.choose_spec coverModel_isICM).toIsSmoothIntegralModel
  coverModel_connected := coverModel_connected

variable (X : ModularPrimeToPICM p hp)
variable (baseModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model)
variable (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p X.model baseModel_isICM)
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
/-- **Bridge**: the base model of the full-model production is Va3's own `𝓜`,
the full prime-to-`p` object of the carrier — not a finite-level quotient. -/
theorem ofPrimeToPFull_baseModel :
    (ofPrimeToPFull X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).baseModel = X.model := rfl

omit [Fact p.Prime] in
/-- **Bridge**: the compact-open tower of the full-model production is the
carrier's own tower of levels `𝓜/H^p` with `H^p ⊆ H₀` ([Va3, 3.2.3 2)]). -/
theorem ofPrimeToPFull_baseTower :
    (ofPrimeToPFull X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).baseTower = X.baseTower := rfl

/-- **Va3 6.2.3's quasi-compactness clause, over the full-model production.**

The deleted bundle `Va3WiringInputs` had the single field `hqcBase`,
quasi-compactness of the ambient model of Va3 6.2.3; it is now the production
datum's own field `baseModel_quasiCompact`, and over the full-model production
that ambient model is Va3's own `𝓜`, so the field is the theorem
`ModularPrimeToPICM.quasiCompact_model`. -/
theorem ofPrimeToPFull_baseModel_quasiCompact :
    QuasiCompact
      (ofPrimeToPFull X baseModel_isICM coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).baseModel.structureMorphism :=
  X.quasiCompact_model

omit [Fact p.Prime] in
/-- **Nonconstancy of the full-model production's compact-open tower.**

It is the carrier's own anti-vacuity theorem
`ModularPrimeToPICM.baseTower_isNonconstant`: the transition
`𝓜/H^p_fine ⟶ 𝓜/H^p(3)` between two actual compact open levels is not an
isomorphism, the witness element of the prime-to-`p` action moving the finer
projection. -/
theorem baseTower_isNonconstant_full :
    (ofPrimeToPFull X baseModel_isICM coverPresentation toBase_etale toBase_surjective
      coverModel_isICM coverModel_connected).transferData.baseTower.IsNonconstant :=
  X.baseTower_isNonconstant

/-- **The honest modular M1 witness at the corrected compact open subgroup, over
the full-model production.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (the transfer
proposition), fed by [Va3, Lemma 6.2.3] at the corrected compact open subgroup
`H₀⁺ = ⟨K(3), δ⟩`.

Neither the quasi-compactness clause nor the nonconstancy of the base
tower is an argument: the first is `ModularPrimeToPICM.quasiCompact_model` for
the **full** model, the second the carrier's anti-vacuity theorem. -/
def honestM1WitnessCorrectedFull :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected
        (ofPrimeToPFull X baseModel_isICM coverPresentation toBase_etale toBase_surjective
          coverModel_isICM coverModel_connected).transferData.hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  honestM1WitnessCorrectedDerived
    (ofPrimeToPFull X baseModel_isICM coverPresentation toBase_etale toBase_surjective
      coverModel_isICM coverModel_connected)
    (baseTower_isNonconstant_full X baseModel_isICM coverPresentation toBase_etale
      toBase_surjective coverModel_isICM coverModel_connected)

/-- **The public Target-M endpoint over the full-model production.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (GST 8.2.4's
preabelian transfer), whose anti-vacuity certificate is `HonestM1Witness`.

The ambient integral canonical model here is Va3's full prime-to-`p` object; the
only clauses still consumed are the integral-canonical-model property of that
object at the exact adjoint generic object and [Va3, 6.1.2] for the Hodge
cover. -/
theorem targetMConclusion_ofPrimeToPFull :
    TargetMConclusion
      (honestM1WitnessCorrectedFull X baseModel_isICM coverPresentation toBase_etale
        toBase_surjective coverModel_isICM coverModel_connected).input.toSpineInput :=
  actualTargetMSpine _

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularHeckePrimeToPModel.ModularPrimeToPICM.quasiCompact_model
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseModel_isICM_full_of_smooth_of_genericIso
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.not_baseModel_isICM_full_of_action_nondiscrete
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.ofPrimeToPFull_baseModel_quasiCompact
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.honestM1WitnessCorrectedFull
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetMConclusion_ofPrimeToPFull
