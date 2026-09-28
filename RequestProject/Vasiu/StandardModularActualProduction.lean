import RequestProject.Vasiu.StandardModularActualExactPresentation
import RequestProject.Vasiu.StandardModularActualCoverNormalization

/-!
# The modular production at the boundary carrying the actual generic objects

Informal source references.

* `Va3_src/Va3_2003.tex`, 6.1.2 (and `GST_src/ST.tex`, §8.2.3): the Hodge-cover
  model is the relative **normalization** of the base model `𝓜` in
  `Sh_{H₁}(G₁,X₁)`; that normalization is (i) a pro-étale cover of `𝓜` and (ii)
  an integral canonical model.
* `Va3_src/Va3_2003.tex`, 3.2.3 1), 2): the integral canonical model is a
  faithfully flat, smooth `O_(v)`-scheme.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the component step, whose fields `C`
  (the generic component comparison) and `I` (the selected integral source
  component) are produced here.
* `Vasiu_integral_models_streamlined.tex`, §8, the transfer proposition whose
  carrier is `CorrectedPreabelianTransferData`.

## What this module does

The production carrier of `StandardModularHeckeProduction` lives over the
*index-blind* boundary `boundaryOfGeneric`, at which one and the same generic
object is attached to the Hodge-cover, adjoint and toric-target indices.  At
that boundary Va3 6.1.2's cover clauses were obtained from invertibility of the
cover-to-adjoint comparison, which the actual objects refute
(`actualModularBoundary_coverToAdjoint_not_isIso`).

This module moves the production to `actualModularBoundary` at the exact package
of `StandardModularExactGenericPackage`, where the three attached objects are
the actual Hodge cover `Spec R`, the actual adjoint quotient `Spec R^σ` and the
actual toric-target class-set object.

* `ActualModularProductionInput` — what the source supplies at that boundary:
  the base integral canonical model `𝓜` of the **adjoint** Shimura variety with
  its compact-open tower ([Va3, 3.2.3]), and the actual Hodge-cover model `𝓜₁`
  as a `CoverModelPresentation` — smooth over `Spec O_(v)`, with an actual
  integral morphism `ν₁ : 𝓜₁ ⟶ 𝓜` (not an isomorphism) whose generic fibre is
  the actual Hodge-cover object — together with étaleness and surjectivity of
  `ν₁`, its integral-canonical-model property, and connectedness of `𝓜₁`.
* `normalization_isNormalization`, `normalization_isVasiuProEtaleCover`,
  `normalizationModel_isICM` — **Va3 6.1.2 at the actual objects**: the
  constructed relative normalization `ν` of `𝓜` in the actual Hodge-cover
  generic object *is* Va3's normalization, is a pro-étale cover and is an
  integral canonical model.  None of the three uses invertibility of the adjoint
  comparison, and none of them is a field of the input.
* `isIso_coverNormalizationMorphism_iff`,
  `cover_iso_adjoint_of_isIso_coverNormalizationMorphism` — **the normalization
  is no longer an isomorphism**: it is one exactly when `ν₁` is, and that would
  force the actual Hodge-cover object and the actual adjoint object to be
  isomorphic schemes, which the source does not provide (the actual morphism
  between them is a proper quotient).
* `transferData` — the corrected production transfer carrier.
* `va3ComponentComparisonC` (**field `C`**), `va3SourceIntegralComponentI`
  (**field `I`**), `va3SourceExtensionDataA` (**field `A`**) at that carrier,
  all argument-free, and `va3SourceDataProducer`, which leaves exactly eleven of
  Va3 6.2.3's seventeen fields to the caller.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularFixedGenericK0Components StandardModularVa3K0Clause
open StandardModularExactGenericObjects StandardModularAdjointGenericObject
open StandardModularExactGenericPackage StandardModularActualGenericBoundary
open StandardModularActualCoverNormalization
open StandardModularVa3GenericBoundaryComponent StandardModularHeckeVa3Component
open StandardModularActualExactPresentation

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

/-! ## 1. What the source supplies at the actual boundary -/

/-- **The source's data for the modular production at the actual boundary.**

Informal source: [Va3, 3.2.3 1), 2)] for the two models and [Va3, 6.1.2] for the
finite morphism between them.

* `baseModel`, `baseModel_isICM`, `baseTower` — Va3's `𝓜`, the integral
  canonical model of the **adjoint** Shimura variety at the exact image level,
  with its compact-open tower.  At this boundary its generic fibre is the actual
  adjoint object `Spec R^σ`, not the Hodge cover.
* `coverPresentation` — Va3's `𝓜₁`: a smooth `O_(v)`-model with an actual
  integral morphism `ν₁ : 𝓜₁ ⟶ 𝓜` over `Spec O_(v)`, whose generic fibre is the
  actual Hodge-cover object and through which Va3's generic-to-model morphism
  factors.  `ν₁` is *not* required to be an isomorphism.
* `toBase_etale`, `toBase_surjective` — [Va3, 6.1.2]: the cover `𝓜₁ → 𝓜` is
  finite étale and surjective (at the exact level the deck group has order two
  and `p ≥ 5`, so the covering is tame).
* `coverModel_isICM` — [Va3, 3.2.3] for `𝓜₁`.
* `coverModel_connected` — connectedness of `𝓜₁`, used by Va3 6.2.3's component
  step.

Nothing in this structure mentions the relative normalization, its pro-étaleness
or its integral-canonical-model property: those are the conclusions proved
below. -/
structure ActualModularProductionInput (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) where
  /-- Va3's base integral canonical model `𝓜` at the adjoint index. -/
  baseModel : IntegralModelScheme (basePrime p hp).localRing
  /-- [Va3, 3.2.3] for `𝓜`, at the actual adjoint generic object. -/
  baseModel_isICM :
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel
  /-- **[Va3, 3.2.3 2)]**: the ambient integral model of the production is
  quasi-compact over `Spec O_(v)`.

  This used to be the single field `hqcBase` of the auxiliary caller bundle
  `Va3WiringInputs`, which no longer exists.  It belongs here, with the model
  it is a property of: the source attaches finite type — in particular
  quasi-compactness — to the compact-open quotients `𝓜/H^p` of [Va3, 3.2.3 2)],
  and Va3 6.2.3 needs it of its ambient model.  On the live production path it
  is never supplied by a caller: it is the theorem
  `productionBaseModel_quasiCompact` (finite level) resp.
  `ModularPrimeToPICM.quasiCompact_model` (full object) of the source-faithful
  prime-to-`p` Hecke carrier. -/
  baseModel_quasiCompact : QuasiCompact baseModel.structureMorphism
  /-- The genuine compact-open tower of finite levels below `𝓜`. -/
  baseTower : FiniteLevelTower (basePrime p hp).localRing baseModel
  /-- Va3's Hodge-cover model `𝓜₁` with its actual integral morphism to `𝓜`. -/
  coverPresentation :
    CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
      five_le_p baseModel baseModel_isICM
  /-- [Va3, 6.1.2]: the cover `ν₁ : 𝓜₁ ⟶ 𝓜` is étale. -/
  toBase_etale : Etale coverPresentation.toBase
  /-- [Va3, 6.1.2]: the cover `ν₁ : 𝓜₁ ⟶ 𝓜` is surjective. -/
  toBase_surjective : Surjective coverPresentation.toBase
  /-- [Va3, 3.2.3] for `𝓜₁`, at the actual Hodge-cover generic object. -/
  coverModel_isICM :
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model
  /-- `𝓜₁` is connected. -/
  coverModel_connected : ConnectedSpace coverPresentation.model.carrier

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-! ## 2. Va3 6.1.2 at the actual objects -/

omit [Fact p.Prime] in
/-- **`ν₁` is a Vasiu pro-étale cover**, being an actual étale surjection
([Va3, 6.1.2]); this is the one-stage case of the pro-étale definition. -/
theorem toBase_isVasiuProEtaleCover :
    ProEtale.IsVasiuProEtaleCover M.coverPresentation.toBase :=
  ProEtale.isVasiuProEtaleCover_of_etale_surjective _ M.toBase_etale M.toBase_surjective

omit [Fact p.Prime] in
/-- **[Va3, 6.1.2], the construction step, at the actual objects**: the source's
morphism `ν₁ : 𝓜₁ ⟶ 𝓜` *is* the relative normalization of `𝓜` in the actual
Hodge-cover generic Shimura variety.

The proof is `CoverModelPresentation.toBase_isNormalization`: `𝓜₁` is smooth
over the integrally closed `O_(v)`, hence its own normalization in its generic
fibre, and normalization is transitive across the integral `ν₁`.  Invertibility
of the cover-to-adjoint comparison — false here — is not used. -/
theorem normalization_isNormalization :
    letI : QuasiCompact (coverToBaseModelHom
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM) :=
      coverToBaseModelHom_quasiCompact _ five_le_p M.baseModel M.baseModel_isICM
    letI : QuasiSeparated (coverToBaseModelHom
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM) :=
      coverToBaseModelHom_quasiSeparated _ five_le_p M.baseModel M.baseModel_isICM
    SchemeNormalization.IsNormalizationOfIn
      (coverToBaseModelHom
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM)
      M.coverPresentation.toBase :=
  M.coverPresentation.toBase_isNormalization

omit [Fact p.Prime] in
/-- **[Va3, 6.1.2] clause (i) at the actual objects**: the relative
normalization `ν` of `𝓜` in the actual Hodge-cover generic object is a pro-étale
cover of `𝓜`.

This is now a theorem of the actual data: `ν` and `ν₁` differ by an isomorphism
over `𝓜`, and `ν₁` is an étale surjection. -/
theorem normalization_isVasiuProEtaleCover :
    ProEtale.IsVasiuProEtaleCover
      (coverNormalizationMorphism
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM) :=
  M.coverPresentation.coverNormalizationMorphism_isVasiuProEtaleCover
    M.toBase_isVasiuProEtaleCover

omit [Fact p.Prime] in
/-- **[Va3, 6.1.2] clause (ii) at the actual objects**: the normalized cover is
an integral canonical model at the actual Hodge-cover index. -/
theorem normalizationModel_isICM :
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)
      (coverNormalizationModel
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM) :=
  M.coverPresentation.coverNormalizationModel_isICM M.coverModel_isICM

/-! ## 3. The normalization is not an isomorphism -/

omit [Fact p.Prime] in
/-- **The corrected normalization morphism is an isomorphism exactly when the
source's cover morphism `ν₁` is.**

At the index-blind boundary `ν` was invertible; here invertibility is neither
assumed nor available, and this equivalence localizes the question in the actual
finite morphism `ν₁ : 𝓜₁ ⟶ 𝓜` of [Va3, 6.1.2]. -/
theorem isIso_coverNormalizationMorphism_iff :
    IsIso (coverNormalizationMorphism
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM) ↔ IsIso M.coverPresentation.toBase := by
  obtain ⟨e, he⟩ := M.coverPresentation.exists_iso_coverNormalizationModel
  constructor
  · intro h
    haveI := h
    have hnu : M.coverPresentation.toBase = e.inv ≫
        coverNormalizationMorphism
          (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
          M.baseModel M.baseModel_isICM := by
      rw [← he, Iso.inv_hom_id_assoc]
    rw [hnu]
    infer_instance
  · intro h
    haveI := h
    rw [← he]
    infer_instance

omit [Fact p.Prime] in
/-- **If the corrected normalization were an isomorphism, the actual Hodge-cover
object and the actual adjoint object would be isomorphic schemes.**

The generic fibre of the normalized cover is the actual Hodge-cover object and
the generic fibre of `𝓜` is the actual adjoint object `Spec R^σ`, so an
invertible `ν` would identify the two.  The only actual morphism between them
that the source provides is the degree-two quotient
`StandardModularAdjointGenericObject.coverToAdjointHom`, which is **not** an
isomorphism; so nothing in the source makes the corrected normalization
invertible, and the collapsed-boundary conclusion that it is one is not
recovered. -/
theorem cover_iso_adjoint_of_isIso_coverNormalizationMorphism
    (h : IsIso (coverNormalizationMorphism
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
      M.baseModel M.baseModel_isICM)) :
    Nonempty ((coverGenericObject p hp).carrier ≅ (adjointGenericObject p hp).carrier) := by
  haveI := h
  obtain ⟨e₁, -⟩ := id M.normalizationModel_isICM
  obtain ⟨e₂, -⟩ := id M.baseModel_isICM
  have hc : ModelGeometryBoundary.genericShimuraVariety
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      coverGenericObject p hp :=
    actualModularBoundary_cover (exactModularGenericPackage p hp five_le_p) _ _
  have ha : ModelGeometryBoundary.genericShimuraVariety
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      adjointGenericObject p hp :=
    actualModularBoundary_adjoint (exactModularGenericPackage p hp five_le_p) _ _
  refine ⟨(eqToIso (congrArg GenericShimuraVariety.carrier hc)).symm ≪≫ e₁.symm ≪≫
    ICMGeometry.genericFibreMapIso (asIso (coverNormalizationMorphism
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
      M.baseModel M.baseModel_isICM)) rfl ≪≫ e₂ ≪≫
    eqToIso (congrArg GenericShimuraVariety.carrier ha)⟩

/-! ## 4. The corrected production transfer carrier -/

/-- **The modular transfer carrier at the boundary carrying the actual generic
objects.**

Its cover inputs are the two theorems above, not caller arguments; its base
model is the source's adjoint integral canonical model with its genuine
compact-open tower. -/
def transferData : CorrectedPreabelianTransferData p hp boundary
    StandardModularGoodEmbedding.rankTwoBoundary
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  M1Production.modularTransferData
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
    five_le_p M.baseModel M.baseModel_isICM M.baseTower
    M.normalization_isVasiuProEtaleCover M.normalizationModel_isICM

/-- The all-level cover of this finite-level transfer datum is the identity (iteration 4, T2b). -/
instance transferData_coverAllLevel_proj_isIso :
    IsIso M.transferData.coverAllLevel.proj := by
  change IsIso (𝟙 _)
  infer_instance

omit [Fact p.Prime] in
/-- The corrected carrier sits at the modular reflex prime. -/
theorem transferData_basePrime : M.transferData.basePrime = basePrime p hp := rfl

omit [Fact p.Prime] in
/-- Its cover model is the relative normalization of [Va3, 6.1.2]. -/
theorem transferData_coverModel :
    M.transferData.coverModel =
      coverNormalizationModel
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM := rfl

omit [Fact p.Prime] in
/-- Its base model is the source's adjoint integral canonical model. -/
theorem transferData_baseModel : M.transferData.baseModel = M.baseModel := rfl

omit [Fact p.Prime] in
/-- **The Hodge-cover model of the corrected production is connected**: it is
the relative normalization, which is isomorphic over `𝓜` to the source's `𝓜₁`.
Unlike at the collapsed boundary, this uses no identification of the cover with
the base model. -/
theorem connectedSpace_coverModel : ConnectedSpace M.transferData.coverModel.carrier := by
  obtain ⟨e, -⟩ := M.coverPresentation.exists_iso_coverNormalizationModel
  haveI := M.coverModel_connected
  exact connectedSpace_of_schemeIso e.symm

/-! ## 4b. The presentation-compatible generic identification of the carrier -/

omit [Fact p.Prime] in
/-- **[Va3, 3.2.3] for `𝓜₁` at the presentation's own generic identification.**

The input field `coverModel_isICM` is the source-facing existential predicate, so
choosing a witness from it yields a generic identification determined only up to
an automorphism of the actual Hodge-cover generic Shimura variety.  Its three
other clauses do not mention the identification at all, and the clause that does
is the presentation's own `genericIso_over`; so the presentation's `genericIso`
is already a legitimate witness, and this theorem says so.  It is the pinned
form of `coverModel_isICM`, with no additional input. -/
theorem coverModel_isICM_of_presentation :
    ICMGeometry.IsIntegralCanonicalModel
      ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).testClass
      M.coverPresentation.model.structureMorphism
      ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
      M.coverPresentation.genericIso :=
  M.coverPresentation.model_isICM_of_exists M.coverModel_isICM

omit [Fact p.Prime] in
/-- **The generic identification of the Hodge-cover model of the corrected
production carrier.**

It is the presentation's own generic identification, transported to the
constructed relative normalization along the canonical normalization
isomorphism.  Nothing is chosen. -/
def coverGenericIso :
    ICMGeometry.genericFibre M.transferData.coverModel.structureMorphism ≅
      M.transferData.coverGenericShimuraVariety.carrier :=
  M.coverPresentation.coverGenericIso

omit [Fact p.Prime] in
/-- The carried generic identification is an identification of `K`-schemes. -/
theorem coverGenericIso_over :
    M.coverGenericIso.hom ≫ M.transferData.coverGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct M.transferData.coverModel.structureMorphism :=
  M.coverPresentation.coverGenericIso_over

omit [Fact p.Prime] in
/-- **The compatibility of the carried generic identification with
`CoverModelPresentation.factorization`.**

Va3's generic-to-model morphism is the carried generic identification followed
by the generic-fibre projection of the Hodge-cover model of the production and
by the normalization morphism `ν`.  This is the explicit compatibility theorem
that ties the carrier's generic identification to the presentation's. -/
theorem coverGenericIso_factorization :
    coverToBaseModelHom
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM =
      M.coverGenericIso.inv ≫
        ICMGeometry.genericFibreProj M.transferData.coverModel.structureMorphism ≫
          M.transferData.coverNormalization :=
  M.coverPresentation.coverGenericIso_factorization

omit [Fact p.Prime] in
/-- **[Va3, 6.1.2] clause (ii) at the actual objects, with the generic
identification pinned.**  The integral-canonical-model property of the
constructed normalization holds at the carried generic identification
`coverGenericIso`, not merely at some unnamed isomorphism. -/
theorem normalizationModel_isICM_of_presentation :
    ICMGeometry.IsIntegralCanonicalModel
      ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).testClass
      M.transferData.coverModel.structureMorphism
      ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
      M.coverGenericIso :=
  M.coverPresentation.coverNormalizationModel_isICM_of_presentation
    M.coverModel_isICM_of_presentation

/-! ## 5. Va3 6.2.3's fields `C`, `I` and `A` at the corrected production -/

/-- **Va3 Lemma 6.2.3's field `C` at the corrected production datum.**

Informal source: Va3, Lemma 6.2.3, line 4712.  Every ingredient is constructed
at the actual objects: the chosen component of the toric-target generic Shimura
variety is the whole scheme (that object being connected, by the class-set
isomorphism with the fine level-three scheme), the matching Hodge-cover
component and the comparison isomorphism come from Deligne functoriality at the
toric-target-to-cover index — invertible there by the class-set theorem
`ℚ^× \ 𝔸_f^× / H^{tor} = {1}`, not by any identification of indices — the
comparison base is Va3's own `K₀ = Frac(W(𝔽̄_p))` over the trivial
reflex-generated Galois base `E`, and the `K₀` clause is the cyclotomic
splitting of the fine level-three base.  There is no caller argument. -/
def va3ComponentComparisonC :
    Va3GenericComponentComparison M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData) :=
  va3ComponentComparison (exactModularBoundaryPresentation (p := p) (hp := hp) five_le_p)
    M.transferData rfl (show (Datum.cover : boundary.Datum) ≠ .adjoint by decide)
    (StandardModularActualVa3Component.toricToCover_functoriality_hom_isIso
      (exactModularGenericPackage p hp five_le_p) M.transferData.targetToCoverFiniteMap
      (StandardModularVa3Arithmetic.targetPrime_eq M.transferData))

/-- **Va3 Lemma 6.2.3's field `I` at the corrected production datum.**

Informal source: Va3, Lemma 6.2.3, the integral component `C''_p` of the
auxiliary integral canonical model over `Spec E_(p)`, together with the
identification of its generic fibre with the selected generic component and with
its inclusion into the cover model.  It is constructed inside the **actual**
normalized Hodge-cover integral canonical model — not inside a finite level, and
not by assuming that the full source object is one connected component: the
connectedness used is that of the source's `𝓜₁`, transported to the
normalization.  There is no caller argument. -/
def va3SourceIntegralComponentI :
    Va3SourceIntegralComponent M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC :=
  haveI := M.connectedSpace_coverModel
  sourceIntegralComponentOf (exactModularBoundaryPresentation (p := p) (hp := hp) five_le_p)
    M.transferData rfl M.va3ComponentComparisonC M.coverGenericIso M.coverGenericIso_over

/-- **Va3 Lemma 6.2.3's field `SFF` at the corrected production datum**, for a
surjective cover model: the selected integral source component is faithfully
flat over the reflex-prime discrete valuation ring. -/
theorem va3SourceIntegralComponent_faithfullyFlat
    (hsurj : Surjective M.transferData.coverModel.structureMorphism) :
    Va3EffectiveGaloisComponentDescent.Va3SelectedSourceComponentFaithfulFlatness
      M.va3SourceIntegralComponentI :=
  haveI := M.connectedSpace_coverModel
  sourceIntegralComponentOf_faithfullyFlat
    (exactModularBoundaryPresentation (p := p) (hp := hp) five_le_p)
    M.transferData rfl hsurj M.va3ComponentComparisonC M.coverGenericIso M.coverGenericIso_over

/-- The old finite-level extension property of the production's base model, from the
production's (old) integral-canonical-model input.  Since iteration 4 the transfer data no
longer carries it; the Va3 6.2.3 producers take it explicitly. -/
theorem transferData_baseEP : M.transferData.BaseFiniteLevelEP :=
  (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).icm_extensionProperty
    M.baseModel_isICM

/-- **The ambient integral data of Va3 6.2.3 at the actual production** (iteration 4): the
integral ambient action and uniqueness into `M_{O_(v₂)}`, derived from the production's own
(old) integral-canonical-model input for the base model.  The Va3 6.2.3 chain itself only asks
for `Va3AmbientIntegralData`, not for a finite-level extension property. -/
noncomputable def va3AmbientData
    {E : Va3FiniteGaloisBase M.transferData.targetPrime.localRing}
    {C : Va3GenericComponentComparison M.transferData E}
    {H : Va3TargetComponentStabilizerData M.transferData E C}
    {P : Va3FiniteAdelicMapCompatibility M.transferData E C H} :
    Va3AmbientIntegralData P :=
  Va3AmbientIntegralData.ofFiniteLevelEP
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP

/-- The old integral-canonical-model witness of `M_{O_(v₂)}` at the actual production, from the
production's own old base ICM input.  It feeds only the conditional derivation of Remark 3.2.15
(`va3Remark3215CompactLevelOpenClosed_of_icm`), which asks for old ICM witnesses of both models;
the Va3 6.2.3 chain itself no longer takes it. -/
theorem va3AmbientICM :
    ICMGeometry.IsIntegralCanonicalModel
      M.transferData.targetGenericShimuraVariety.testClass
      M.transferData.baseModelOverTargetPrime.structureMorphism
      (ICMGeometry.genericFibreStruct
        M.transferData.baseModelOverTargetPrime.structureMorphism)
      (Iso.refl _) where
  smooth := M.transferData.baseModelOverTargetPrime_smooth
  surjective := M.transferData.baseModelOverTargetPrime_surjective
  genericIso_over := by simp
  extensionProperty := M.transferData.baseModelOverTargetPrime_extensionProperty
    (StandardModularVa3SourceFields.hrestrict M.transferData) M.transferData_baseEP

/-- **Va3 Lemma 6.2.3's field `A` at the corrected production datum**: the
healthy-base-change package at the trivial reflex-generated Galois base.  The
boundary interprets healthy regularity by the smooth test class at every index,
and the modular arithmetic base map is an isomorphism, hence smooth. -/
def va3SourceExtensionDataA :
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
      M.transferData).SourceExtensionData :=
  trivialGaloisBase_sourceExtensionData M.transferData
    ((actualModularBoundary
      (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety_testClass _ _ _ _ _)
    ((actualModularBoundary
      (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety_testClass _ _ _ _ _)
    (by
      haveI := StandardModularVa3Arithmetic.arithmeticBaseMap_isIso M.transferData
      infer_instance)

/-- **The Va3 6.2.3 source-data producer at the corrected production datum.**

Six of the seventeen fields are supplied internally — `E`, `A`, `C`, `I`,
`hrestrict` and `hp2` — and the remaining eleven (`K`, `Q`, `H`, `R`, `P`, `N`,
`SFF`, `T`, `G`, `V`, `F`) are still the caller's. -/
def va3SourceDataProducer :=
  StandardModularVa3SourceFields.modularVa3Lemma623SourceData
    M.transferData five_le_p M.transferData_baseEP M.va3ComponentComparisonC
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA

/-- **The honest modular M1 witness at the corrected production datum.**

Its arguments are Va3 6.2.3's source package at this carrier, nonconstancy of
the base compact-open tower, and nontriviality of the resulting transfer. -/
def honestM1Witness
    (sourceData : Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData M.transferData)
    (tower_nonconstant : M.transferData.baseTower.IsNonconstant)
    (transfer_nontrivial : sourceData.HasNontrivialTransfer) :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected M.transferData.hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  M1Production.modularHonestM1Witness
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
    five_le_p M.baseModel M.baseModel_isICM M.baseTower
    M.normalization_isVasiuProEtaleCover M.normalizationModel_isICM
    sourceData tower_nonconstant transfer_nontrivial

end ActualModularProductionInput

end StandardModularActualProduction
end VasiuICM
