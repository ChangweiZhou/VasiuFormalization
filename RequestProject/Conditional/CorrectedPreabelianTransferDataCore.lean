import RequestProject.Conditional.CorrectedPreabelianTransferBase

/-!
The corrected preabelian transfer data `CorrectedPreabelianTransferData` and its derived base-change objects (split out of `CorrectedPreabelianTransferSourceData`).
-/

namespace VasiuICM

universe u v w

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

attribute [local instance] genericInclusion_quasiCompact
  genericInclusion_quasiSeparated

/-! ## 6. The corrected preabelian transfer source data -/

/-! The target derived subgroup is not caller-selected.  It is the actual
scheme-theoretic image of the closed immersion from the cover derived group;
the Hopf first isomorphism theorem constructs the resulting identification. -/

namespace DerivedImageData

variable {G H : AffineGroupHopf ℚ}

noncomputable def image (f : AffineGroupHopf.Hom G H)
    (hf : Function.Surjective f) : H.ClosedSubgroup :=
  ⟨HopfIdeal.kerOfSurjective f hf⟩

noncomputable def identification (f : AffineGroupHopf.Hom G H)
    (hf : Function.Surjective f) :
    AffineGroupHopf.Hom G (image f hf).toAffineGroup :=
  HopfIdeal.quotientKerBialgHom f hf

theorem identification_isIso (f : AffineGroupHopf.Hom G H)
    (hf : Function.Surjective f) :
    (identification f hf).IsIsomorphism := by
  exact (HopfIdeal.quotientKerOfSurjectiveBialgEquiv f hf).bijective

theorem identification_commutes (f : AffineGroupHopf.Hom G H)
    (hf : Function.Surjective f) :
    AffineGroupHopf.Hom.comp (image f hf).inclusion (identification f hf) = f := by
  ext a
  rfl

end DerivedImageData

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

/- **The corrected source data of GST §8.2.4.**

Its fields are partitioned exactly as Objective C6 requires.

**Constructed / actual.**  The corrected good-Hodge-cover datum of Job B (which
carries the actual groups `G`, `G₁`, the actual morphism `G₁ → G`, the actual
centre, the actual reflex fields, the actual good lattice, the actual flat
integral models at `p` and the named local levels); the actual target group
`G₂`, the actual morphism `G₂ → G`, the actual derived closed subgroups and the
actual isogeny `G₂^der → G^der`; the actual isomorphism `G₁^der ≅ G₂^der`; the
actual equality `E(G₁,X₁) = E(G,X)` and the actual inclusion
`E(G,X) ≤ E(G₂,X₂)`; the actual primes `v`, `v₂` with the actual divisibility;
the actual models `M`, `M₁` as actual schemes over the actual `Spec O_(v)`; the
actual finite-level tower with actually étale transitions; the actual level
compatibility as an actual containment of actual subgroups.  Genuine
reductivity of the three integral models and hyperspeciality of the named
local levels remain separate source obligations.

**External boundary.**  The chosen generic Shimura varieties, the Shimura
vocabulary `S`, and the good-embedding boundary
`Lb` inherited from Jobs A and B.  The ICM clauses themselves are concrete. -/
namespace IntegralModelAtP

/-- The actual `p`-adic integral level attached to the integral model stored
in the transfer carrier: extend a `Z_p`-point to `Q_p`, identify the resulting
generic-fibre point with a point of `G`, and take the image subgroup. -/
noncomputable def padicIntegralLevel
    {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf.{0, v} ℚ}
    (M : IntegralModelAtP p hp G) :
    Subgroup (G.Points (RationalPadicField p hp)) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (IntLocalizedAt p hp) ℤ_[p] :=
    RingHom.toAlgebra (intLocalizedAtToPadicInt p)
  letI : Algebra (IntLocalizedAt p hp) ℚ_[p] :=
    RingHom.toAlgebra (intLocalizedAtToPadic p)
  letI : IsScalarTower (IntLocalizedAt p hp) ℤ_[p] ℚ_[p] :=
    IsScalarTower.of_algebraMap_eq'
      (padicInt_inclusion_comp_intLocalizedAtToPadicInt p).symm
  letI : IsScalarTower (IntLocalizedAt p hp) ℚ ℚ_[p] :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact
    ((AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
        M.genericFibreComparison).comp
      ((AffineGroupHopf.pointsBaseChangeEquiv M.model ℚ ℚ_[p]).symm.toMonoidHom.comp
        (AffineGroupHopf.Points.mapAlg M.model
          (IsScalarTower.toAlgHom (IntLocalizedAt p hp) ℤ_[p] ℚ_[p])))).range

end IntegralModelAtP

/-- The cover and adjoint reflex fields are equal as soon as the toric reflex
field is already contained in the adjoint reflex field.

This is the reusable, semantically prior form of the reflex-field calculation
needed to index the cover canonical model: it depends only on the corrected
Hodge cover and the source-field inclusion, not on any integral-model data. -/
theorem coverReflexField_eq_of_toric_le
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData p hp S L)
    (h : (S.toricReflexField C.coverDatum).field ≤
      (S.reflexField C.adjointDatum).field) :
    S.reflexField C.coverDatum = S.reflexField C.adjointDatum := by
  apply ReflexNumberField.ext
  rw [C.reflexField_eq_sup]
  exact sup_eq_left.mpr h

/-- The corrected source data of GST §8.2.4, on the actual represented
groups, integral models, levels, Shimura data, reflex fields, and schemes. -/
structure CorrectedPreabelianTransferData (p : ℕ) (hp : p.Prime)
    (S : ShimuraDatumBoundary.{v})
    (Lb : GoodEmbeddingBoundary.{v}) (B : ModelGeometryBoundary.{v} S) where
  /-- **Job B, load-bearing**: the corrected good Hodge cover `(G₁,X₁) → (G,X)`
  with all of its actual carriers. -/
  hodgeCover : CorrectedGoodHodgeCoverSourceData.{v} p hp S Lb
  /-- **The target Shimura pair `(G₂,X₂)`**, on an actual represented
  `ℚ`-group. -/
  targetGroup : AffineGroupHopf.{0, v} ℚ
  /-- Its datum `X₂`. -/
  targetDatum : S.Datum
  /-- `(G₂,X₂)` is a Shimura pair. -/
  targetIsShimuraPair : S.IsShimuraPair targetGroup targetDatum
  /-- **The map of Shimura pairs `(G₂,X₂) → (G,X)`**, group side: an actual
  morphism of actual represented groups. -/
  targetToBase : AffineGroupHopf.Hom targetGroup hodgeCover.adjointGroup
  /-- The same map on the datum side: `targetToBase` takes `X₂` into `X` in
  the exact sense of Va3 §2.4. -/
  targetToBase_mapsDatum :
    S.MapsDatum targetToBase targetDatum hodgeCover.adjointDatum
  /-- The actual closed immersion of the Hodge-cover derived group into the
  target.  Its scheme-theoretic image constructs `G₂^der` internally. -/
  coverDerivedEmbedding :
    AffineGroupHopf.Hom hodgeCover.coverDerived.toAffineGroup targetGroup
  /-- The displayed morphism is a closed immersion, so the Hopf first
  isomorphism theorem identifies the cover derived group with its image. -/
  coverDerivedEmbedding_isClosedImmersion :
    Function.Surjective coverDerivedEmbedding
  /-- The semantically prior actual restriction
  `G₁^der → G₂ → G^ad` is a central isogeny after factoring through
  the internally fixed whole adjoint subgroup.  The later restriction from
  the scheme-theoretic image `G₂^der` is derived below by transport across
  the Hopf first-isomorphism identification; callers do not state the
  image-level conclusion consumed by the finite-map package. -/
  coverDerivedToBase_isCentralIsogeny :
    AffineGroupHopf.Hom.IsCentralIsogeny
      ((AffineGroupHopf.ClosedSubgroup.whole hodgeCover.adjointGroup).factorMap
        (AffineGroupHopf.Hom.comp targetToBase
          coverDerivedEmbedding)
        (by
          intro a ha
          change a = 0 at ha
          rw [ha, map_zero]))
  /-- An actual flat `Z_(p)`-model of `G₂` with the correct generic fibre.
  This field does not by itself prove that `G_{2,Q_p}` is unramified. -/
  targetIntegralModel : IntegralModelAtP.{v} p hp targetGroup
  /-- **The exact target model is unramified:** it is smooth, has genuinely
  reductive geometric fibres, and has the named target as generic fibre. -/
  targetIntegralModel_isUnramifiedAtP : targetIntegralModel.IsUnramified
  /-- The actual local level `H_{2p} <= G₂(Q_p)`. -/
  targetPAdicLevel : PAdicLevel p hp targetGroup
  /-- **The target level is hyperspecial at the chosen integral model:** the
  named subgroup `H_{2p}` is literally the `Z_p`-points of the represented
  target model.  This is the level-identification half of the GST §8.2.4
  unramified/hyperspecial source input, at the exact dependent target. -/
  targetPAdicLevel_isHyperspecial :
    targetPAdicLevel.subgroup = targetIntegralModel.padicIntegralLevel
  /-- The actual prime-to-`p` level `H₂^p <= G₂(A_f^p)`. -/
  targetAwayFromPLevel : AwayFromPLevel p hp targetGroup
  /-- The actual assembled level `H₂ <= G₂(A_f)`. -/
  targetFiniteAdelicLevel : FiniteAdelicLevel targetGroup
  /-- The target local level maps to the base local level. -/
  targetToBasePAdicLevelCompatibility :
    targetPAdicLevel.MapsTo hodgeCover.adjointPAdicLevel targetToBase
  /-- The target prime-to-`p` level maps to the base prime-to-`p` level. -/
  targetToBaseAwayFromPLevelCompatibility :
    targetAwayFromPLevel.MapsTo hodgeCover.adjointAwayFromPLevel targetToBase
  /-- The target finite-adelic level maps to the base finite-adelic level. -/
  targetToBaseFiniteAdelicLevelCompatibility :
    targetFiniteAdelicLevel.MapsTo
      hodgeCover.adjointFiniteAdelicLevel targetToBase
  /-- **The finite map used in Va3 Lemma 6.2.3**, group side.  After the
  toric-part/quasi-fibre-product replacement of Va3 3.2.7(3), the target
  quadruple maps to the auxiliary Hodge-cover quadruple.  This is an actual
  represented group morphism; it is not reconstructed from the derived-group
  isomorphism. -/
  targetToCover : AffineGroupHopf.Hom targetGroup hodgeCover.coverGroup
  /-- The same finite comparison on Shimura data. -/
  targetToCover_mapsDatum :
    S.MapsDatum targetToCover targetDatum hodgeCover.coverDatum
  /-- On the actual closed immersion of the cover derived group into the
  target, the finite comparison restricts to the cover-derived inclusion.
  This is semantically prior to the inverse-identification square used by the
  finite Shimura map; that square is derived below from the Hopf first
  isomorphism theorem. -/
  targetToCover_coverDerivedEmbedding_commutes :
    AffineGroupHopf.Hom.comp targetToCover coverDerivedEmbedding =
      hodgeCover.coverDerived.inclusion
  /-- The target local level maps into the Hodge-cover local level. -/
  targetToCoverPAdicLevelCompatibility :
    targetPAdicLevel.MapsTo hodgeCover.coverPAdicLevel targetToCover
  /-- The target prime-to-`p` level maps into the Hodge-cover level. -/
  targetToCoverAwayFromPLevelCompatibility :
    targetAwayFromPLevel.MapsTo hodgeCover.coverAwayFromPLevel targetToCover
  /-- The target finite-adelic level maps into the Hodge-cover level. -/
  targetToCoverFiniteAdelicLevelCompatibility :
    targetFiniteAdelicLevel.MapsTo hodgeCover.coverFiniteAdelicLevel targetToCover
  /-- **The toric factor introduces no larger reflex field:**
  `E(Res_{K/ℚ} 𝔾_m,h_T) ⊆ E(G,X)`.  Together with the already carried
  Vasiu 6.5.1.1(c) compositum theorem, this implies
  `E(G₁,X₁) = E(G,X)`.  The transfer carrier therefore asks only for this
  semantically prior inclusion, not for the equality consumed downstream. -/
  toricReflexField_le_adjoint :
    (S.toricReflexField hodgeCover.coverDatum).field ≤
      (S.reflexField hodgeCover.adjointDatum).field
  /-- **`E(G₂,X₂) ⊇ E(G,X)`**: an actual inclusion of actual subfields of the
  fixed `AlgebraicClosure ℚ`, replacing the old
  `TargetReflexFieldIdentification : Prop`. -/
  baseReflexField_le :
    (S.reflexField hodgeCover.adjointDatum).field ≤ (S.reflexField targetDatum).field
  /-- **The prime `v` of `E(G,X)`**, an actual prime ideal of the actual ring of
  integers. -/
  basePrime : ReflexPrimeDatum (S.reflexField hodgeCover.adjointDatum)
  /-- **`M`**, the actual integral canonical model of `(G,X,H_p,v)`: an actual
  scheme over the actual `Spec O_(v)`. -/
  baseModel : IntegralModelScheme basePrime.localRing
  /-- `M` is the finite level `H_p` of an integral canonical model ([Va3, 3.2.3]): a
  finite-level model (smooth, surjective, generically identified) with a pro-étale
  all-level object over it carrying the extension property.  (Iteration 4: this replaces
  the old single-object predicate, which asserted the extension property at the finite
  level itself — false for real non-compact data, audit item 2a.) -/
  baseGenericIso : ICMGeometry.genericFibre baseModel.structureMorphism ≅
    (B.genericShimuraVariety hodgeCover.adjointGroup
      hodgeCover.adjointFiniteAdelicLevel hodgeCover.adjointDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).carrier
  /-- The finite-level geometry of `M` along `baseGenericIso` (smooth, surjective, generic
  identification over the fraction field). -/
  baseModel_isSmoothIntegralModel : ICMGeometry.IsSmoothIntegralModel baseModel.structureMorphism
    (B.genericShimuraVariety hodgeCover.adjointGroup
      hodgeCover.adjointFiniteAdelicLevel hodgeCover.adjointDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).structureMorphism baseGenericIso
  /-- A pro-étale all-level object over `M` carries the extension property. -/
  baseModel_allLevelEP : ICMGeometry.HasAllLevelCoverWithEP
    (B.genericShimuraVariety hodgeCover.adjointGroup
      hodgeCover.adjointFiniteAdelicLevel hodgeCover.adjointDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).testClass
    baseModel.structureMorphism
  /-- **The finite-level tower `M/H^(p)`** of GST Cor. 8.2.3, with actually
  étale transitions. -/
  baseTower : FiniteLevelTower basePrime.localRing baseModel
  /-- **`M₁`**, the normalization of `M` in `Sh(G₁,X₁)/H_{1p}`: an actual scheme
  over the actual `Spec O_(v)`. -/
  coverModel : IntegralModelScheme basePrime.localRing
  /-- The actual map from the generic Shimura variety into `M`, specifying the
  generic object in which `M₁` is the normalization. -/
  coverGenericToBaseModel : GenericToModelMap
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).carrier
    baseModel.carrier
  /-- The actual morphism `M₁ ⟶ M`. -/
  coverNormalization : coverModel.carrier ⟶ baseModel.carrier
  /-- It is actually a morphism over `Spec O_(v)`. -/
  coverNormalization_over :
    coverNormalization ≫ baseModel.structureMorphism = coverModel.structureMorphism
  /-- It actually realizes Mathlib's constructed relative normalization in
  `Sh(G₁,X₁)/H_{1p}`. -/
  coverNormalization_isNormalization : SchemeNormalization.IsNormalizationOfIn
    coverGenericToBaseModel.hom coverNormalization
  /-- **`M₁` is a pro-étale cover of `M`** (GST Cor. 8.2.3), on the actual
  morphism. -/
  coverModel_proEtale : ProEtale.IsVasiuProEtaleCover coverNormalization
  /-- `M₁` is a finite-level model of `(G₁,X₁,H_{1p},v)`: geometry only.  Its all-level
  extension property follows from the base's (`TransferCoverFromBase`, [Va3, 3.2.3.1 5)]);
  the old single-object predicate (audit item 2b) is no longer demanded. -/
  coverGenericIso : ICMGeometry.genericFibre coverModel.structureMorphism ≅
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).carrier
  /-- The finite-level geometry of `M₁` along `coverGenericIso`. -/
  coverModel_isSmoothIntegralModel : ICMGeometry.IsSmoothIntegralModel
    coverModel.structureMorphism
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).structureMorphism coverGenericIso
  /-- **The all-level Hodge-cover object `𝓜₁ ⟶ M₁`** (iteration 4, T2b).  Va3 6.2.3 takes its
  component `𝒞_p` in the all-level object, which has the extension property; the finite level is
  reached as a quotient.  Its existence follows from the base's all-level object by relative
  normalization (`TransferCoverFromBase.coverModel_hasAllLevelCoverWithEP_of_baseModel`). -/
  coverAllLevel : ICMGeometry.AllLevelCoverWithEP
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).testClass
    coverModel.structureMorphism
  /-- `𝓜₁` is a healthy regular test scheme (regular formally smooth, [Va3, 6.2.3]). -/
  coverAllLevel_healthy :
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).testClass.IsHealthyRegular
      coverAllLevel.structureMorphism
  /-- `𝓜₁ ⟶ M₁` is integral (a limit of finite étale covers). -/
  coverAllLevel_integral : IsIntegralHom coverAllLevel.proj

namespace CorrectedPreabelianTransferData

variable {B : ModelGeometryBoundary.{v} S}

/-- **`M` is the finite level of an integral canonical model** (the corrected predicate). -/
theorem baseModel_isFiniteLevelOfICM (D : CorrectedPreabelianTransferData p hp S Lb B) :
    B.IsFiniteLevelOfICM D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.baseModel :=
  ⟨⟨D.baseGenericIso, D.baseModel_isSmoothIntegralModel⟩, D.baseModel_allLevelEP⟩

/-- **`M₁` is a finite-level model.** -/
theorem coverModel_isFiniteLevelModel (D : CorrectedPreabelianTransferData p hp S Lb B) :
    B.IsFiniteLevelModel D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.coverModel :=
  ⟨D.coverGenericIso, D.coverModel_isSmoothIntegralModel⟩

/-- The derived subgroup of the actual adjoint base group is its whole
represented group.  It is constructed internally rather than selected by a
caller. -/
noncomputable abbrev baseDerived
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.hodgeCover.adjointGroup.ClosedSubgroup :=
  AffineGroupHopf.ClosedSubgroup.whole D.hodgeCover.adjointGroup

/-- The target derived group is the scheme-theoretic image of the actual
cover-derived closed immersion. -/
noncomputable def targetDerived (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.targetGroup.ClosedSubgroup :=
  DerivedImageData.image D.coverDerivedEmbedding
    D.coverDerivedEmbedding_isClosedImmersion

/-- The target-to-base restriction lands in the internally constructed whole
adjoint derived subgroup. -/
theorem targetToBase_mapsDerived
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ∀ a ∈ D.baseDerived.ideal.toIdeal,
      (AffineGroupHopf.Hom.comp D.targetToBase D.targetDerived.inclusion) a = 0 := by
  intro a ha
  change a = 0 at ha
  rw [ha, map_zero]

/-- The actual composite from the cover derived group through the target to
the adjoint group, factored through the internally fixed whole adjoint derived
subgroup.  This precedes the scheme-theoretic-image presentation of the target
derived group. -/
noncomputable def coverDerivedToBase
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom D.hodgeCover.coverDerived.toAffineGroup
      D.baseDerived.toAffineGroup :=
  D.baseDerived.factorMap
    (AffineGroupHopf.Hom.comp D.targetToBase D.coverDerivedEmbedding)
    (by
      intro a ha
      change a = 0 at ha
      rw [ha, map_zero])

/-- The derived-group morphism is the canonical factorization of the actual
restriction of `targetToBase` through the actual base derived subgroup. -/
noncomputable def derivedIsogeny
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom D.targetDerived.toAffineGroup
      D.baseDerived.toAffineGroup :=
  D.baseDerived.factorMap
    (AffineGroupHopf.Hom.comp D.targetToBase D.targetDerived.inclusion)
    D.targetToBase_mapsDerived

/-- The internally constructed derived morphism is induced by
`targetToBase`; its square with the two subgroup inclusions commutes. -/
theorem derivedIsogeny_commutes
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.comp D.targetToBase D.targetDerived.inclusion =
      AffineGroupHopf.Hom.comp D.baseDerived.inclusion D.derivedIsogeny := by
  exact (D.baseDerived.inclusion_comp_factorMap
    (AffineGroupHopf.Hom.comp D.targetToBase D.targetDerived.inclusion)
    D.targetToBase_mapsDerived).symm

/-- The Hopf first-isomorphism identification of the cover derived group with
the internally constructed target derived image. -/
noncomputable def coverDerivedIdentification
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom D.hodgeCover.coverDerived.toAffineGroup
      D.targetDerived.toAffineGroup :=
  DerivedImageData.identification D.coverDerivedEmbedding
    D.coverDerivedEmbedding_isClosedImmersion

theorem coverDerivedIdentification_isIso
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverDerivedIdentification.IsIsomorphism :=
  DerivedImageData.identification_isIso D.coverDerivedEmbedding
    D.coverDerivedEmbedding_isClosedImmersion

theorem coverDerivedIdentification_commutes
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.comp D.targetDerived.inclusion
        D.coverDerivedIdentification =
      D.coverDerivedEmbedding :=
  DerivedImageData.identification_commutes D.coverDerivedEmbedding
    D.coverDerivedEmbedding_isClosedImmersion

/-- Restricting `targetToBase` to the constructed target-derived image and
then pulling back along the canonical cover-derived identification recovers
the semantically prior actual composite. -/
theorem derivedIsogeny_comp_coverDerivedIdentification
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.comp D.derivedIsogeny
        D.coverDerivedIdentification =
      D.coverDerivedToBase := by
  apply AffineGroupHopf.Hom.ext
  intro a
  obtain ⟨a, rfl⟩ := D.baseDerived.ideal.mkAlgHom_surjective a
  rfl

/-- The central-isogeny theorem on the later scheme-theoretic image is
derived from the actual cover-derived composite by transport across the Hopf
first-isomorphism.  It is no longer a field of the public carrier. -/
theorem derivedIsogeny_isCentralIsogeny
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.derivedIsogeny.IsCentralIsogeny := by
  apply AffineGroupHopf.Hom.IsCentralIsogeny.of_comp_isomorphism
    D.coverDerivedIdentification_isIso
  rw [D.derivedIsogeny_comp_coverDerivedIdentification]
  exact D.coverDerivedToBase_isCentralIsogeny

/-- The inverse of the internally constructed derived-group identification
is automatically a central isogeny: every represented-group isomorphism has
trivial finite flat central kernel and is fppf surjective. -/
theorem targetToCover_derived_isCentralIsogeny
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.IsCentralIsogeny
      D.coverDerivedIdentification_isIso.inv :=
  D.coverDerivedIdentification_isIso.inv_isIsomorphism.isCentralIsogeny

/-- On derived groups the finite comparison is exactly the inverse of the
internally constructed identification `G₁^der ≅ G₂^der`.  This is a theorem,
not caller data: compose the actual closed-immersion square with the canonical
inverse supplied by the Hopf first isomorphism theorem. -/
theorem targetToCover_derived_commutes
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.comp D.targetToCover D.targetDerived.inclusion =
      AffineGroupHopf.Hom.comp D.hodgeCover.coverDerived.inclusion
        D.coverDerivedIdentification_isIso.inv := by
  let e := D.coverDerivedIdentification
  let he := D.coverDerivedIdentification_isIso
  have hsquare : AffineGroupHopf.Hom.comp
      (AffineGroupHopf.Hom.comp D.targetToCover D.targetDerived.inclusion) e =
      D.hodgeCover.coverDerived.inclusion := by
    rw [AffineGroupHopf.Hom.comp_assoc]
    have heq : AffineGroupHopf.Hom.comp D.targetDerived.inclusion e =
        D.coverDerivedEmbedding := by
      simpa [e] using! D.coverDerivedIdentification_commutes
    rw [heq, D.targetToCover_coverDerivedEmbedding_commutes]
  have hcancel := congrArg (fun f => AffineGroupHopf.Hom.comp f he.inv) hsquare
  dsimp only [e, he] at hcancel
  simpa only [AffineGroupHopf.Hom.comp_assoc,
    D.coverDerivedIdentification_isIso.inv_comp,
    AffineGroupHopf.Hom.id_comp] using hcancel

/-- **`p ≥ 5`**, inherited from the Job B carrier (Vasiu §6.4.2; GST §8.2.4
concludes for characteristic at least `5`). -/
theorem five_le_p (D : CorrectedPreabelianTransferData p hp S Lb B) : 5 ≤ p :=
  D.hodgeCover.five_le_p

/-- **The target reflex prime `v₂` is constructed internally.**  It is the
prime supplied by lying-over for the actual finite integral extension of rings
of integers induced by `E(G,X) ⊆ E(G₂,X₂)`. -/
noncomputable def targetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ReflexPrimeDatum (S.reflexField D.targetDatum) :=
  D.basePrime.lift D.baseReflexField_le

/-- The internally constructed target prime lies over the carried base prime. -/
theorem targetPrime_liesOver
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.basePrime.LiesOver D.baseReflexField_le D.targetPrime :=
  D.basePrime.lift_liesOver D.baseReflexField_le

/-- **`E(G₁,X₁) = E(G,X)` is derived.**  Vasiu 6.5.1.1(c) identifies
the cover reflex field with the compositum of the adjoint and toric reflex
fields; the transfer input now supplies only that the toric factor lies in the
adjoint field. -/
theorem coverReflexField_eq (D : CorrectedPreabelianTransferData p hp S Lb B) :
    S.reflexField D.hodgeCover.coverDatum =
      S.reflexField D.hodgeCover.adjointDatum := by
  exact coverReflexField_eq_of_toric_le D.hodgeCover D.toricReflexField_le_adjoint

/-- **`E(G₂,X₂) ⊇ E(G₁,X₁)`**, *proved* from the actual equality
`E(G₁,X₁) = E(G,X)` and the actual inclusion `E(G,X) ≤ E(G₂,X₂)`.  This is the
exact chain `E(G₂,X₂) ⊇ E(G₁,X₁) = E(G,X)` that GST §8.2.4 invokes; in the old
carrier it was two unrelated bare `Prop`s. -/
theorem coverReflexField_le_target (D : CorrectedPreabelianTransferData p hp S Lb B) :
    (S.reflexField D.hodgeCover.coverDatum).field ≤ (S.reflexField D.targetDatum).field := by
  rw [D.coverReflexField_eq]
  exact D.baseReflexField_le

/-- The prime of the auxiliary cover quadruple, transported across the actual
source equality `E(G₁,X₁) = E(G,X)`. -/
noncomputable def coverPrime (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ReflexPrimeDatum (S.reflexField D.hodgeCover.coverDatum) :=
  D.coverReflexField_eq.symm ▸ D.basePrime

/-- The represented group, finite-adelic level, datum, and transported prime
for the cover, assembled at their exact dependent indices.  This is the
canonical-model index consumed by the Gate 3D boundary migration. -/
noncomputable def coverCanonicalModelIndex
    (D : CorrectedPreabelianTransferData p hp S Lb B) : CanonicalModelIndex S where
  group := D.hodgeCover.coverGroup
  level := D.hodgeCover.coverFiniteAdelicLevel
  datum := D.hodgeCover.coverDatum
  reflexPrime := D.coverPrime

/-- The transported cover prime lies below `v₂` for the actual inclusion
`E(G₁,X₁) ⊆ E(G₂,X₂)`. -/
theorem coverPrime_liesOver_targetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverPrime.LiesOver D.coverReflexField_le_target D.targetPrime := by
  exact ReflexPrimeDatum.liesOver_transport_source D.coverReflexField_eq
    D.baseReflexField_le D.basePrime D.targetPrime D.targetPrime_liesOver

/-- **The actual finite comparison map used by Va3 Lemma 6.2.3.**

This bundles the whole-group morphism, datum map, compatible finite-adelic
levels, inverse derived-group identification, reflex-field inclusion, and
prime lying-over relation into Va3 §2.4's finite quadruple.  It contains no
generic component, descent datum, open component, EP transfer, or ICM
conclusion. -/
noncomputable def targetToCoverFiniteMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    FiniteShimuraQuadrupleMap S
      D.targetGroup D.hodgeCover.coverGroup
      D.targetDatum D.hodgeCover.coverDatum
      D.targetFiniteAdelicLevel
      D.hodgeCover.coverFiniteAdelicLevel
      D.targetPrime D.coverPrime where
  tripleMap :=
    { sourceIsShimuraPair := D.targetIsShimuraPair
      targetIsShimuraPair := D.hodgeCover.coverIsShimuraPair
      pairMap :=
        { hom := D.targetToCover
          mapsDatum := D.targetToCover_mapsDatum }
      sourceDerived := D.targetDerived
      targetDerived := D.hodgeCover.coverDerived
      derivedMap := D.coverDerivedIdentification_isIso.inv
      derivedMap_commutes := D.targetToCover_derived_commutes
      derivedMap_isCentralIsogeny := D.targetToCover_derived_isCentralIsogeny
      levelCompatibility := D.targetToCoverFiniteAdelicLevelCompatibility }
  targetReflexField_le_source := D.coverReflexField_le_target
  sourcePrime_liesOver_target := D.coverPrime_liesOver_targetPrime

/-- **GST §8.2.4's map `(G₂,X₂,H₂p,v₂) → (G,X,H_p,v)` bundled as an
actual finite map of Shimura quadruples.**  Finiteness is not an extra field:
it is exactly the carried isogeny on the actual derived groups, now related to
the underlying group morphism by the commutative derived square. -/
noncomputable def targetToBaseFiniteMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    FiniteShimuraQuadrupleMap S
      D.targetGroup D.hodgeCover.adjointGroup
      D.targetDatum D.hodgeCover.adjointDatum
      D.targetFiniteAdelicLevel
      D.hodgeCover.adjointFiniteAdelicLevel
      D.targetPrime D.basePrime where
  tripleMap :=
    { sourceIsShimuraPair := D.targetIsShimuraPair
      targetIsShimuraPair := D.hodgeCover.adjointIsShimuraPair
      pairMap :=
        { hom := D.targetToBase
          mapsDatum := D.targetToBase_mapsDatum }
      sourceDerived := D.targetDerived
      targetDerived := D.baseDerived
      derivedMap := D.derivedIsogeny
      derivedMap_commutes := D.derivedIsogeny_commutes
      derivedMap_isCentralIsogeny := D.derivedIsogeny_isCentralIsogeny
      levelCompatibility := D.targetToBaseFiniteAdelicLevelCompatibility }
  targetReflexField_le_source := D.baseReflexField_le
  sourcePrime_liesOver_target := D.targetPrime_liesOver

/-- **The actual local homomorphism `O_(v) → O_(v₂)`** attached to the actual
divisibility `v₂ ∣ v`. -/
noncomputable def localizationHom (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.basePrime.localRing →+* D.targetPrime.localRing :=
  ReflexPrimeDatum.localizationHom D.targetPrime_liesOver

/-- The arithmetic base extension `O_(v) → O_(v₂)` in GST §8.2.4 is
injective.  It is obtained by localizing the injective inclusion of the two
rings of integers at primes lying above one another. -/
theorem localizationHom_injective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Function.Injective D.localizationHom :=
  ReflexPrimeDatum.localizationHom_injective D.targetPrime_liesOver

/-- The algebra structure on `O_(v₂)` induced by the actual localized reflex
field inclusion `O_(v) → O_(v₂)`. -/
noncomputable def localizationAlgebra
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Algebra D.basePrime.localRing D.targetPrime.localRing :=
  D.localizationHom.toAlgebra

/-- **The reflex-prime local extension is flat.**  The localized map is
injective, hence `O_(v₂)` is torsion-free over the DVR `O_(v)`.  A localization
of a ring of integers at a prime is a Dedekind domain, and torsion-free modules
over a Dedekind domain are flat. -/
theorem localizationAlgebra_flat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    letI := D.localizationAlgebra
    Module.Flat D.basePrime.localRing D.targetPrime.localRing := by
  letI := D.localizationAlgebra
  letI : Module.IsTorsionFree D.basePrime.localRing D.targetPrime.localRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      simpa [localizationAlgebra] using! D.localizationHom_injective)
  apply (IsDedekindDomain.flat_iff_torsion_eq_bot).2
  rw [← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

/-- The map of local rings induced by a prime lying over another prime is a
local homomorphism. -/
theorem localizationHom_isLocalHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsLocalHom D.localizationHom := by
  unfold localizationHom ReflexPrimeDatum.localizationHom
  infer_instance

/-- **The reflex-prime extension is faithfully flat.**  Flatness was proved
from torsion-freeness over the source DVR; faithfulness follows because the
actual map is local between local rings. -/
theorem localizationHom_faithfullyFlat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.localizationHom.FaithfullyFlat := by
  letI := D.localizationAlgebra
  letI : Module.Flat D.basePrime.localRing D.targetPrime.localRing :=
    D.localizationAlgebra_flat
  letI : IsLocalHom (algebraMap D.basePrime.localRing
      D.targetPrime.localRing) := by
    simpa [localizationAlgebra] using! D.localizationHom_isLocalHom
  simpa [RingHom.FaithfullyFlat, localizationAlgebra] using!
    (Module.FaithfullyFlat.of_flat_of_isLocalHom
      (A := D.basePrime.localRing) (B := D.targetPrime.localRing))

/-- The induced map between the actual fraction fields used as the generic
bases of the source and target local rings. -/
noncomputable def genericLocalizationHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    FractionRing D.basePrime.localRing →+* FractionRing D.targetPrime.localRing :=
  ReflexPrimeDatum.fractionRingHom D.targetPrime_liesOver

/-- The actual morphism of generic arithmetic bases
`Spec Frac(O_(v₂)) → Spec Frac(O_(v))`. -/
noncomputable def genericBaseMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ICMGeometry.genericBase D.targetPrime.localRing ⟶
      ICMGeometry.genericBase D.basePrime.localRing :=
  Spec.map (CommRingCat.ofHom D.genericLocalizationHom)

/-- The base map carried by the source-shaped finite quadruple map is exactly
the reflex-prime generic base map already constructed arithmetically. -/
theorem targetToBaseFiniteMap_genericBaseMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.targetToBaseFiniteMap.genericBaseMap = D.genericBaseMap := rfl

/-- The integral and generic arithmetic maps form the actual commutative
square of bases required to compare generic fibres after passage from `v` to
`v₂`. -/
theorem genericBaseMap_compat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ICMGeometry.genericInclusion D.targetPrime.localRing ≫
        Spec.map (CommRingCat.ofHom D.localizationHom) =
      D.genericBaseMap ≫ ICMGeometry.genericInclusion D.basePrime.localRing := by
  rw [ICMGeometry.genericInclusion, ICMGeometry.genericInclusion,
    genericBaseMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  -- Mathlib v4.31: compare the two algebra structures on the fraction fields first.
  have h := (ReflexPrimeDatum.fractionRingHom_algebraMap D.targetPrime_liesOver x).symm
  try simp only [atPrime_fractionRing_algebraMap_eq_v431'] at h ⊢
  simpa [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    instAlgebraAtPrimeFractionRing] using! h

/-- The reflex-prime extension as the existing base-change package: both its
integral and generic scheme morphisms are constructed from the actual field
inclusion and prime lying-over relation, and their square commutes. -/
noncomputable def arithmeticBaseMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ICMBaseChange.ArithmeticBaseMap D.basePrime.localRing
      D.targetPrime.localRing where
  baseMap := Spec.map (CommRingCat.ofHom D.localizationHom)
  genericMap := D.genericBaseMap
  compat := D.genericBaseMap_compat

/-- **The arithmetic generic-fibre square is cartesian.**  Thus
`Frac(O_(v₂))` is the base change of `Frac(O_(v))` along
`O_(v) → O_(v₂)`, which is the precise base hypothesis required by the
extension-property transfer theorem. -/
theorem arithmeticBaseMap_cartesian
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ICMBaseChange.IsCartesian D.arithmeticBaseMap := by
  unfold ICMBaseChange.IsCartesian arithmeticBaseMap genericBaseMap
    ICMGeometry.genericInclusion
  exact (AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
    (ReflexPrimeDatum.fractionRing_isPushout
      D.targetPrime_liesOver))

/-- On spectra, the actual arithmetic base morphism
`Spec O_(v₂) → Spec O_(v)` is flat. -/
theorem arithmeticBaseMap_flat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Flat D.arithmeticBaseMap.baseMap := by
  letI := D.localizationAlgebra
  letI : Module.Flat D.basePrime.localRing D.targetPrime.localRing :=
    D.localizationAlgebra_flat
  change Flat (Spec.map (CommRingCat.ofHom D.localizationHom))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact D.localizationAlgebra_flat

/-- The arithmetic base morphism is surjective as well as flat: it is the
scheme morphism associated with the faithfully flat local extension
`O_(v) → O_(v₂)`. -/
theorem arithmeticBaseMap_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.arithmeticBaseMap.baseMap := by
  change Surjective (Spec.map (CommRingCat.ofHom D.localizationHom))
  exact (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom D.localizationHom)).mpr
      D.localizationHom_faithfullyFlat |>.2

/-- The actual reflex-prime base morphism is affine.  Together with the
flatness and surjectivity proved above, this makes it the affine fpqc cover
used in the component-descent part of Va3 Lemma 6.2.3. -/
theorem arithmeticBaseMap_isAffineHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsAffineHom D.arithmeticBaseMap.baseMap := by
  change IsAffineHom (Spec.map (CommRingCat.ofHom D.localizationHom))
  infer_instance

/-- The reflex-prime base morphism is quasi-compact, hence is an fpqc cover in
the usual flat-surjective-quasi-compact sense. -/
theorem arithmeticBaseMap_quasiCompact
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    QuasiCompact D.arithmeticBaseMap.baseMap := by
  letI : IsAffineHom D.arithmeticBaseMap.baseMap :=
    D.arithmeticBaseMap_isAffineHom
  infer_instance

/-- **Effective fpqc descent of morphisms along the actual reflex-prime
extension.**  For every target scheme, a morphism over `O_(v₂)` with the
usual equality on the double overlap descends uniquely to `O_(v)`.  This is
the general-target descent theorem instantiated on the exact arithmetic map
used by the Target-M production model. -/
theorem arithmeticBaseMap_descendsMorphisms
    (D : CorrectedPreabelianTransferData p hp S Lb B) (Z : Scheme.{0}) :
    FpqcDescent.DescendsMorphismsAlong D.arithmeticBaseMap.baseMap Z := by
  letI : IsAffineHom D.arithmeticBaseMap.baseMap :=
    D.arithmeticBaseMap_isAffineHom
  letI : Flat D.arithmeticBaseMap.baseMap := D.arithmeticBaseMap_flat
  letI : Surjective D.arithmeticBaseMap.baseMap :=
    D.arithmeticBaseMap_surjective
  exact FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target
    D.arithmeticBaseMap.baseMap

/-- **`M_{O_(v₂)}`**: the actual base change of the actual model `M` along the
actual local homomorphism, as an actual fibre product of schemes. -/
noncomputable def baseModelOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IntegralModelScheme D.targetPrime.localRing :=
  D.baseModel.baseChange D.localizationHom

/-- **`M₁,O_(v₂)`**, the actual base change of the Hodge-cover normalization
model along `O_(v) → O_(v₂)`. -/
noncomputable def coverModelOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IntegralModelScheme D.targetPrime.localRing :=
  D.coverModel.baseChange D.localizationHom

/-- The actual base change of `M₁ → M` to the target reflex prime.  Both its
source and target are the fibre products constructed above. -/
noncomputable def coverNormalizationOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverModelOverTargetPrime.carrier ⟶ D.baseModelOverTargetPrime.carrier :=
  Limits.pullback.lift
    (Limits.pullback.fst D.coverModel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom)) ≫ D.coverNormalization)
    (Limits.pullback.snd D.coverModel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom)))
    (by rw [Category.assoc, D.coverNormalization_over, Limits.pullback.condition])

/-- The selected target generic Shimura variety over `Frac(O_(v₂))`. -/
noncomputable abbrev targetGenericShimuraVariety
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    GenericShimuraVariety (S.reflexField D.targetDatum) D.targetPrime :=
  B.genericShimuraVariety D.targetGroup D.targetFiniteAdelicLevel
    D.targetDatum (S.reflexField D.targetDatum) D.targetPrime

/-- The selected Hodge-cover generic Shimura variety whose integral canonical
model is `D.coverModel`.  Naming it keeps the two base-change legs in the
strict-henselian comparison visibly attached to their actual Shimura
objects. -/
noncomputable abbrev coverGenericShimuraVariety
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    GenericShimuraVariety
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime :=
  B.genericShimuraVariety D.hodgeCover.coverGroup
    D.hodgeCover.coverFiniteAdelicLevel
    D.hodgeCover.coverDatum
    (S.reflexField D.hodgeCover.adjointDatum) D.basePrime

/-- The same auxiliary Hodge-cover Shimura variety indexed by its own reflex
field and transported prime.  This is the codomain used by the actual Va3
finite comparison `G₂ → G₁`; the equality with the base reflex field is
kept visible rather than erased from the finite quadruple. -/
noncomputable abbrev coverGenericShimuraVarietyAtCoverPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    GenericShimuraVariety
      (S.reflexField D.hodgeCover.coverDatum) D.coverPrime :=
  B.genericShimuraVariety D.hodgeCover.coverGroup
    D.hodgeCover.coverFiniteAdelicLevel
    D.hodgeCover.coverDatum
    (S.reflexField D.hodgeCover.coverDatum) D.coverPrime

/-- The selected base generic Shimura variety whose integral canonical model
is `D.baseModel`. -/
noncomputable abbrev baseGenericShimuraVariety
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    GenericShimuraVariety
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime :=
  B.genericShimuraVariety D.hodgeCover.adjointGroup
    D.hodgeCover.adjointFiniteAdelicLevel
    D.hodgeCover.adjointDatum
    (S.reflexField D.hodgeCover.adjointDatum) D.basePrime

/-- The source functoriality statement for `(G₂,X₂) → (G,X)`, expressed over
the already constructed reflex-prime generic-base map. -/
abbrev TargetGenericFunctoriality
    (D : CorrectedPreabelianTransferData p hp S Lb B) :=
  GenericShimuraBaseChangeMap D.baseGenericShimuraVariety
    D.targetGenericShimuraVariety D.genericBaseMap

/-- **The actual GST generic Shimura morphism, constructed from the finite
quadruple map.**  The only deliberately external theorem used is the
actual-object-indexed canonical Shimura functoriality/pro-finiteness theorem
in `ModelGeometryBoundary`, cited there to [De2, Cor. 5.4] and Va3 §2.4.
Integrality is part of that precise pro-finite consequence; QC and QS are
derived above. -/
noncomputable def targetGenericFunctoriality
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.TargetGenericFunctoriality := by
  change GenericShimuraBaseChangeMap
    (B.genericShimuraVariety D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel
      D.hodgeCover.adjointDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime)
    (B.genericShimuraVariety D.targetGroup
      D.targetFiniteAdelicLevel D.targetDatum
      (S.reflexField D.targetDatum) D.targetPrime)
    D.genericBaseMap
  rw [← D.targetToBaseFiniteMap_genericBaseMap]
  exact B.finiteMapFunctoriality D.targetToBaseFiniteMap

/-- The generic functoriality statement for the actual finite comparison
`(G₂,X₂,H₂,v₂) → (G₁,X₁,H₁,v₁)` used in Va3 Lemma 6.2.3. -/
abbrev TargetToCoverGenericFunctoriality
    (D : CorrectedPreabelianTransferData p hp S Lb B) :=
  GenericShimuraBaseChangeMap D.coverGenericShimuraVarietyAtCoverPrime
    D.targetGenericShimuraVariety D.targetToCoverFiniteMap.genericBaseMap

/-- **The actual generic Shimura morphism used for Va3's component
comparison.**  It is constructed from `targetToCoverFiniteMap` by the same
narrow [De2, Cor. 5.4] / Va3 §2.4 functoriality boundary. -/
noncomputable def targetToCoverGenericFunctoriality
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.TargetToCoverGenericFunctoriality :=
  B.finiteMapFunctoriality D.targetToCoverFiniteMap

/-- The actual target generic morphism into `M_{O_(v₂)}` constructed from
generic Shimura functoriality and the generic-fibre clause of the base
integral canonical model.  The intermediate isomorphism is the canonical
base change of the already-proved identification `M_K ≅ Sh(G,X)`. -/
noncomputable def targetGenericToBaseChange
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (F : D.TargetGenericFunctoriality) :
    GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier := by
  let e := D.baseGenericIso
  let he := D.baseModel_isSmoothIntegralModel
  let e₂ := ICMBaseChange.baseChangeGenericIso D.arithmeticBaseMap e
    he.genericIso_over
  letI : QuasiCompact (ICMGeometry.genericInclusion D.targetPrime.localRing) :=
    genericInclusion_quasiCompact D.targetPrime.localRing
  letI : QuasiSeparated (ICMGeometry.genericInclusion D.targetPrime.localRing) :=
    genericInclusion_quasiSeparated D.targetPrime.localRing
  letI : QuasiCompact
      (ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism) := by
    change QuasiCompact (Limits.pullback.fst _
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  letI : QuasiSeparated
      (ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism) := by
    change QuasiSeparated (Limits.pullback.fst _
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  letI : QuasiCompact (F.hom ≫ e₂.inv) := by infer_instance
  letI : QuasiSeparated (F.hom ≫ e₂.inv) := by infer_instance
  exact
    { hom := F.hom ≫ e₂.inv ≫
        ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism
      quasiCompact := by infer_instance
      quasiSeparated := by infer_instance }

/-- The constructed generic-to-model morphism lies over the ordinary generic
inclusion `Spec Frac(O_(v₂)) → Spec O_(v₂)`.  Thus it is the actual morphism in
which GST normalizes `M_{O_(v₂)}`, rather than merely an unrelated QC/QS map
between the underlying schemes. -/
theorem targetGenericToBaseChange_over
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (F : D.TargetGenericFunctoriality) :
    (D.targetGenericToBaseChange F).hom ≫
        D.baseModelOverTargetPrime.structureMorphism =
      D.targetGenericShimuraVariety.structureMorphism ≫
        ICMGeometry.genericInclusion D.targetPrime.localRing := by
  let e := D.baseGenericIso
  let he := D.baseModel_isSmoothIntegralModel
  let e₂ := ICMBaseChange.baseChangeGenericIso D.arithmeticBaseMap e
    he.genericIso_over
  have he₂inv : e₂.inv ≫
      ICMGeometry.genericFibreStruct D.baseModelOverTargetPrime.structureMorphism =
      Limits.pullback.snd D.baseGenericShimuraVariety.structureMorphism
        D.genericBaseMap := by
    change e₂.inv ≫ ICMGeometry.genericFibreStruct
        (ICMBaseChange.baseChangeStruct D.arithmeticBaseMap
          D.baseModel.structureMorphism) =
      Limits.pullback.snd D.baseGenericShimuraVariety.structureMorphism
        D.arithmeticBaseMap.genericMap
    rw [← ICMBaseChange.baseChangeGenericIso_over D.arithmeticBaseMap e
      he.genericIso_over]
    simp [e₂]
  change (F.hom ≫ e₂.inv ≫
      ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism) ≫ _ = _
  calc
    _ = (F.hom ≫ e₂.inv) ≫
        (ICMGeometry.genericFibreProj
            D.baseModelOverTargetPrime.structureMorphism ≫
          D.baseModelOverTargetPrime.structureMorphism) := by simp
    _ = (F.hom ≫ e₂.inv) ≫
        (ICMGeometry.genericFibreStruct
            D.baseModelOverTargetPrime.structureMorphism ≫
          ICMGeometry.genericInclusion D.targetPrime.localRing) := by
      rw [ICMGeometry.genericFibre_condition]
    _ = F.hom ≫ (e₂.inv ≫
        ICMGeometry.genericFibreStruct
          D.baseModelOverTargetPrime.structureMorphism) ≫
        ICMGeometry.genericInclusion D.targetPrime.localRing := by simp
    _ = _ := by rw [he₂inv, ← Category.assoc, F.commutes]

/-- **`M` is actually smooth over `Spec O_(v)`**, *derived* from the fact that
it is an integral canonical model.  In the old carrier `IsSourceSmooth` was an
independent caller-chosen predicate. -/
theorem baseModel_smooth (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Smooth D.baseModel.structureMorphism :=
  D.baseModel_isFiniteLevelOfICM.1.smooth

/-- **`M₁` is actually smooth over `Spec O_(v)`**, derived the same way. -/
theorem coverModel_smooth (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Smooth D.coverModel.structureMorphism :=
  D.coverModel_isFiniteLevelModel.smooth

/-- The Hodge-cover model is surjective over `Spec O_(v)`, as part of its
actual integral-canonical-model property. -/
theorem coverModel_surjective (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.coverModel.structureMorphism :=
  D.coverModel_isFiniteLevelModel.surjective

/-- The base model is actually faithfully supported over `O_(v)`: its
structure morphism is surjective, as part of the concrete ICM definition. -/
theorem baseModel_surjective (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.baseModel.structureMorphism :=
  D.baseModel_isFiniteLevelOfICM.1.surjective

/-- **The target-prime ambient model is smooth.**  GST's
`M_{O_(v₂)}` is the actual base change of the source integral canonical model
`M/O_(v)`.  Smoothness therefore follows from the source ICM and stability of
smooth morphisms under arbitrary base change; no ramification hypothesis on
`O_(v) → O_(v₂)` is needed for this conclusion. -/
theorem baseModelOverTargetPrime_smooth
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Smooth D.baseModelOverTargetPrime.structureMorphism := by
  letI : Smooth D.baseModel.structureMorphism := D.baseModel_smooth
  change Smooth (Limits.pullback.snd D.baseModel.structureMorphism
    (Spec.map (CommRingCat.ofHom D.localizationHom)))
  infer_instance

/-- The same target-prime base change remains surjective over
`Spec O_(v₂)`, because surjectivity is stable under arbitrary base change. -/
theorem baseModelOverTargetPrime_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.baseModelOverTargetPrime.structureMorphism := by
  letI : Surjective D.baseModel.structureMorphism := D.baseModel_surjective
  change Surjective (Limits.pullback.snd D.baseModel.structureMorphism
    (Spec.map (CommRingCat.ofHom D.localizationHom)))
  infer_instance

/-- In particular the target-prime ambient model is flat over its local base,
the flatness used in the open-and-closed component analysis of Va3 6.2.3. -/
theorem baseModelOverTargetPrime_flat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Flat D.baseModelOverTargetPrime.structureMorphism := by
  letI : Smooth D.baseModelOverTargetPrime.structureMorphism :=
    D.baseModelOverTargetPrime_smooth
  infer_instance

/-- The base-changed Hodge-cover model is likewise smooth over the target
local ring. -/
theorem coverModelOverTargetPrime_smooth
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Smooth D.coverModelOverTargetPrime.structureMorphism := by
  letI : Smooth D.coverModel.structureMorphism := D.coverModel_smooth
  change Smooth (Limits.pullback.snd D.coverModel.structureMorphism
    (Spec.map (CommRingCat.ofHom D.localizationHom)))
  infer_instance

/-- The base-changed Hodge-cover model remains surjective over the target
local base. -/
theorem coverModelOverTargetPrime_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.coverModelOverTargetPrime.structureMorphism := by
  letI : Surjective D.coverModel.structureMorphism := D.coverModel_surjective
  change Surjective (Limits.pullback.snd D.coverModel.structureMorphism
    (Spec.map (CommRingCat.ofHom D.localizationHom)))
  infer_instance

/-- **The old single-object extension property of `M` at its finite level** (audit item 2a).
It is no longer part of the transfer data (iteration 4); the theorems that still use it take it
as an explicit hypothesis, so each remaining use is visible.  It fails for real non-compact
data. -/
def BaseFiniteLevelEP (D : CorrectedPreabelianTransferData p hp S Lb B) : Prop :=
  ICMGeometry.HasExtensionProperty
    (B.genericShimuraVariety D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
    D.baseModel.structureMorphism

/-- The old single-object extension property of `M₁` at its finite level (audit item 2b);
explicit hypothesis, as `BaseFiniteLevelEP`. -/
def CoverFiniteLevelEP (D : CorrectedPreabelianTransferData p hp S Lb B) : Prop :=
  ICMGeometry.HasExtensionProperty
    (B.genericShimuraVariety D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
    D.coverModel.structureMorphism

/-- The base model has the old finite-level extension property, *given* `BaseFiniteLevelEP`. -/
theorem baseModel_extensionProperty (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hEP : D.BaseFiniteLevelEP) :
    ICMGeometry.HasExtensionProperty
      (B.genericShimuraVariety D.hodgeCover.adjointGroup
        D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
        (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
      D.baseModel.structureMorphism :=
  hEP

/-- The old single-object ICM property of `M`, from the corrected field and
`BaseFiniteLevelEP`. -/
theorem baseModel_isICM_of (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hEP : D.BaseFiniteLevelEP) :
    B.IsIntegralCanonicalModel D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.baseModel :=
  D.baseModel_isFiniteLevelOfICM.1.toIsIntegralCanonicalModel hEP

/-- The old single-object ICM property of `M₁`, from the corrected field and
`CoverFiniteLevelEP`. -/
theorem coverModel_isICM_of (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hEP : D.CoverFiniteLevelEP) :
    B.IsIntegralCanonicalModel D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.coverModel :=
  D.coverModel_isFiniteLevelModel.toIsIntegralCanonicalModel hEP

/-- The target-prime ambient model has the extension property for the target
Shimura test class as soon as the single source clause actually used in the
ascent argument is supplied: a healthy-regular target test scheme remains
healthy-regular after restriction along `Spec O_(v₂) → Spec O_(v)`.

Cartesianness of the generic square and the source extension property are now
proved internally; neither ascent nor double-ascent stability is needed for
this direction. -/
theorem baseModelOverTargetPrime_extensionProperty
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    ICMGeometry.HasExtensionProperty
      D.targetGenericShimuraVariety.testClass
      D.baseModelOverTargetPrime.structureMorphism := by
  change ICMGeometry.HasExtensionProperty
    D.targetGenericShimuraVariety.testClass
    (ICMBaseChange.baseChangeStruct D.arithmeticBaseMap
      D.baseModel.structureMorphism)
  exact ICMBaseChange.hasExtensionProperty_baseChange_of_restrict
    D.arithmeticBaseMap D.arithmeticBaseMap_cartesian hrestrict
    (D.baseModel_extensionProperty hEP)

/-- The Hodge-cover model has the old finite-level extension property, *given*
`CoverFiniteLevelEP`. -/
theorem coverModel_extensionProperty (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hEP : D.CoverFiniteLevelEP) :
    ICMGeometry.HasExtensionProperty
      (B.genericShimuraVariety D.hodgeCover.coverGroup
        D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
        (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
      D.coverModel.structureMorphism :=
  hEP

/-- The source normalization morphism is actually integral, because it is
identified with the constructed relative normalization. -/
theorem coverNormalization_isIntegralHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.coverNormalization :=
  D.coverNormalization_isNormalization.isIntegralHom

/-- The source normalization is actually a cover of the base model: its
concrete pro-étale realization supplies surjectivity. -/
theorem coverNormalization_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.coverNormalization :=
  D.coverModel_proEtale.surjective

/-- The displayed target-prime normalization morphism is genuinely the
pullback of `M₁ → M` along the projection
`M_{O_(v₂)} → M`.  This records the source's base-change square on the actual
schemes rather than as a compatibility proposition. -/
theorem coverNormalizationOverTargetPrime_isPullback
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsPullback
      (Limits.pullback.fst D.coverModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom)))
      D.coverNormalizationOverTargetPrime
      D.coverNormalization
      (Limits.pullback.fst D.baseModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom))) := by
  let g := Spec.map (CommRingCat.ofHom D.localizationHom)
  refine IsPullback.of_bot ?_
    (by simp only [coverNormalizationOverTargetPrime, Limits.pullback.lift_fst])
    (IsPullback.of_hasPullback D.baseModel.structureMorphism g)
  rw [D.coverNormalization_over]
  convert IsPullback.of_hasPullback D.coverModel.structureMorphism g using 1
  change D.coverNormalizationOverTargetPrime ≫
      Limits.pullback.snd D.baseModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom)) =
    Limits.pullback.snd D.coverModel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom))
  simp only [coverNormalizationOverTargetPrime, Limits.pullback.lift_snd]

/-- **The Hodge-cover normalization remains pro-étale after passage to the
target reflex prime.**  This is the actual base-change theorem applied to the
actual square above, and supplies the pro-étale cover present before Va3
selects the target open-and-closed component. -/
theorem coverNormalizationOverTargetPrime_proEtale
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ProEtale.IsVasiuProEtaleCover D.coverNormalizationOverTargetPrime :=
  ProEtale.IsVasiuProEtaleCover.of_isPullback
    D.coverNormalizationOverTargetPrime_isPullback D.coverModel_proEtale

/-- **The base-changed Hodge-cover normalization is still integral.**
The source morphism `M₁ → M` is an actual relative normalization, hence is
integral.  The displayed morphism over `O_(v₂)` is its actual pullback, so
integrality follows from stability under arbitrary base change.  This is the
scheme-theoretic integral input available before Va3 selects the target
open-and-closed component. -/
theorem coverNormalizationOverTargetPrime_integral
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.coverNormalizationOverTargetPrime := by
  exact MorphismProperty.of_isPullback
    (P := @IsIntegralHom) D.coverNormalizationOverTargetPrime_isPullback
      D.coverNormalization_isIntegralHom

/-! ### The all-level Hodge-cover object over the target reflex prime (iteration 4, T2b)

Va3 6.2.3 selects its component in the all-level object `𝓜₁`, not in the finite level `M₁`.
The source chain below is therefore stated for `𝓜₁` with its map `𝓜₁ ⟶ M₁ ⟶ M`. -/

/-- `𝓜₁` as an integral model over `O_(v)`. -/
noncomputable def coverAllLevelModel
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IntegralModelScheme D.basePrime.localRing where
  carrier := D.coverAllLevel.carrier
  structureMorphism := D.coverAllLevel.structureMorphism

/-- The composite `𝓜₁ ⟶ M₁ ⟶ M`. -/
noncomputable def coverAllLevelToBase
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverAllLevel.carrier ⟶ D.baseModel.carrier :=
  D.coverAllLevel.proj ≫ D.coverNormalization

@[reassoc (attr := simp)]
theorem coverAllLevelToBase_over
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverAllLevelToBase ≫ D.baseModel.structureMorphism =
      D.coverAllLevel.structureMorphism := by
  simp only [coverAllLevelToBase, Category.assoc, D.coverNormalization_over]
  rfl

/-- `𝓜₁ ⟶ M` is integral. -/
theorem coverAllLevelToBase_isIntegralHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.coverAllLevelToBase := by
  letI := D.coverAllLevel_integral
  letI := D.coverNormalization_isIntegralHom
  change IsIntegralHom (D.coverAllLevel.proj ≫ D.coverNormalization)
  infer_instance

/-- **`𝓜₁,O_(v₂)`**, the base change of the all-level cover to the target reflex prime. -/
noncomputable def coverAllLevelOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IntegralModelScheme D.targetPrime.localRing :=
  D.coverAllLevelModel.baseChange D.localizationHom

/-- The base change of `𝓜₁ ⟶ M` to the target reflex prime. -/
noncomputable def coverAllLevelToBaseOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverAllLevelOverTargetPrime.carrier ⟶ D.baseModelOverTargetPrime.carrier :=
  Limits.pullback.lift
    (Limits.pullback.fst D.coverAllLevel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom)) ≫ D.coverAllLevelToBase)
    (Limits.pullback.snd D.coverAllLevel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom)))
    (by rw [Category.assoc, D.coverAllLevelToBase_over, Limits.pullback.condition])

theorem coverAllLevelToBaseOverTargetPrime_isPullback
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsPullback
      (Limits.pullback.fst D.coverAllLevel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom)))
      D.coverAllLevelToBaseOverTargetPrime
      D.coverAllLevelToBase
      (Limits.pullback.fst D.baseModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom))) := by
  let g := Spec.map (CommRingCat.ofHom D.localizationHom)
  refine IsPullback.of_bot ?_
    (by simp only [coverAllLevelToBaseOverTargetPrime, Limits.pullback.lift_fst])
    (IsPullback.of_hasPullback D.baseModel.structureMorphism g)
  rw [D.coverAllLevelToBase_over]
  convert IsPullback.of_hasPullback D.coverAllLevel.structureMorphism g using 1
  -- Mathlib v4.31: `convert` also leaves the (definitional) object equality.
  all_goals first
    | rfl
    | (change D.coverAllLevelToBaseOverTargetPrime ≫
          Limits.pullback.snd D.baseModel.structureMorphism
            (Spec.map (CommRingCat.ofHom D.localizationHom)) =
        Limits.pullback.snd D.coverAllLevel.structureMorphism
          (Spec.map (CommRingCat.ofHom D.localizationHom))
       simp only [coverAllLevelToBaseOverTargetPrime, Limits.pullback.lift_snd])

theorem coverAllLevelToBaseOverTargetPrime_integral
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.coverAllLevelToBaseOverTargetPrime := by
  exact MorphismProperty.of_isPullback
    (P := @IsIntegralHom) D.coverAllLevelToBaseOverTargetPrime_isPullback
      D.coverAllLevelToBase_isIntegralHom

/-- **The base-changed Hodge-cover normalization is still a cover.**
This is the surjectivity half of the concrete pro-étale realization over the
target reflex prime.  Together with
`coverNormalizationOverTargetPrime_integral`, it identifies the actual
integral surjective morphism on which the derived-isogeny transfer acts. -/
theorem coverNormalizationOverTargetPrime_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.coverNormalizationOverTargetPrime :=
  D.coverNormalizationOverTargetPrime_proEtale.surjective

/-- **The kernel of the isogeny `G₂^der → G^der` is an actual central closed
subgroup** of the actual represented group `G₂^der`. -/
theorem derivedIsogeny_kernel_isCentral
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    (AffineGroupHopf.Hom.kernel D.derivedIsogeny).IsCentral :=
  D.derivedIsogeny_isCentralIsogeny.central

/-- **`G₁^der ≅ G₂^der` on actual points**: the identification of derived groups
required by Vasiu Rm. 3.2.7 10) is an actual isomorphism of actual point groups
for every commutative `ℚ`-algebra. -/
noncomputable def coverDerivedPointsEquiv
    (D : CorrectedPreabelianTransferData p hp S Lb B) (A : Type) [CommRing A] [Algebra ℚ A] :
    D.hodgeCover.coverDerived.toAffineGroup.Points A ≃* D.targetDerived.toAffineGroup.Points A :=
  D.coverDerivedIdentification_isIso.pointsMulEquiv A

/-- Pointwise compatibility of the actual local levels in `Q_p`-points. -/
theorem pointsMap_mem_base_pAdicLevel
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    {g : D.targetGroup.Points (RationalPadicField p hp)}
    (hg : g ∈ D.targetPAdicLevel.subgroup) :
    AffineGroupHopf.Hom.pointsMap
        (A := RationalPadicField p hp) D.targetToBase g ∈
      D.hodgeCover.adjointPAdicLevel.subgroup :=
  D.targetToBasePAdicLevelCompatibility ⟨g, hg, rfl⟩

/-- The étale transitions of the actual finite-level tower are concrete Vasiu
pro-étale covers whenever they are surjective. -/
theorem tower_transition_proEtale (D : CorrectedPreabelianTransferData p hp S Lb B)
    {i j : D.baseTower.Level} (hij : i ≤ j)
    (hsurj : Surjective (D.baseTower.transition hij)) :
    ProEtale.IsVasiuProEtaleCover (D.baseTower.transition hij) :=
  ProEtale.isVasiuProEtaleCover_of_etale_surjective _
    (D.baseTower.transition_etale hij) hsurj

end CorrectedPreabelianTransferData

end VasiuICM
