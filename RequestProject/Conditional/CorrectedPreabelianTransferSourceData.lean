import RequestProject.Conditional.Va3GaloisComponentDescentCore

/-!
Va3 Lemma 6.2.3: compact quotient, normalization comparison, the transfer theorem, the corrected endpoint, the satisfiability probe and regression guards.  The earlier parts live in the modules imported above (split for build time, iteration 4).
-/

namespace VasiuICM

universe u v w

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

attribute [local instance] genericInclusion_quasiCompact
  genericInclusion_quasiSeparated

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}


/-- **The exact strict-henselian component comparison object named in Va3,
Lemma 6.2.3.**

This is a target statement/object for the next source deduction, not an
external theorem field: it selects genuine represented components of the
actual source model and the actual constructed target normalization after
base change to the common strict henselization, together with an actual
isomorphism over that base.  Constructing this object from the finite Shimura
comparison and effective Galois descent is the remaining Va3 proof step. -/
structure Va3StrictHenselianComponentComparison
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (H : Va3CommonStrictHenselization D)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) where
  sourceComponent : SchemeConnectedComponent H.sourceModel.carrier
  targetComponent : SchemeConnectedComponent (H.targetModel g).carrier
  comparison : SchemeConnectedComponentIsoOver H.sourceModel (H.targetModel g)
    sourceComponent targetComponent

/-- **A surjectively covered integral open immersion is clopen.**

Suppose `N → U → Y` has surjective first map, the second map is an open
immersion, and the composite is integral.  Integrality makes the composite
universally closed.  Universal closedness descends across a surjective
precomposition, so `U → Y` has closed image.  An open immersion is already a
preimmersion; closed image therefore upgrades it to a closed immersion.

This is the exact scheme-theoretic argument behind the word "closed" in
GST's "open closed subscheme": once the normalization covers the selected
open component surjectively, closedness is not an additional source theorem. -/
theorem isClosedImmersion_of_isOpenImmersion_of_surjective_of_comp_isIntegral
    {N U Y : Scheme.{v}} (n : N ⟶ U) (i : U ⟶ Y)
    (hopen : IsOpenImmersion i) (hsurj : Surjective n)
    (hint : IsIntegralHom (n ≫ i)) : IsClosedImmersion i := by
  letI : IsOpenImmersion i := hopen
  letI : Surjective n := hsurj
  letI : IsIntegralHom (n ≫ i) := hint
  letI : UniversallyClosed i := UniversallyClosed.of_comp_surjective n i
  exact IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range

/-- **The transfer theorem of GST §8.2.4, built from the proof of [Va3, Lem. 6.2.3] /
[Va6, Prop. 2.4.3] — not the statement of Lemma 6.2.3** (audit N09 of
`VASIU_HOSTILE_AUDIT_2026-09-20_ROUND2.md`).  Lemma 6.2.3 is an equivalence (the model
of one quadruple exists and has the EP iff the other's does) together with a clause on
connected components over `O_(v)^sh`; this structure has different hypotheses and a
one-directional conclusion.

Inputs, all actual: `M₁` is a pro-étale cover of `M`; `E(G₁,X₁) = E(G,X)`;
`E(G,X) ≤ E(G₂,X₂)`; `G₁^der ≅ G₂^der`; `G₂^der → G^der` is an isogeny.

The target generic morphism is constructed above from source-level Shimura
functoriality and the base ICM. Output, all actual: an actual scheme `U` with
an actual open immersion into the actual base change `M_{O_(v₂)}`, and an actual morphism
`M₂ ⟶ U` which is a pro-étale cover, realizes the normalization of
`M_{O_(v₂)}` in `Sh(G₂,X₂)/H_{2p}`, and makes `M₂` an integral canonical model
of `(G₂,X₂,H_{2p},v₂)`.  Closedness of `U → M_{O_(v₂)}` follows from
the preceding theorem, because the normalization morphism is integral and the
pro-étale cover is surjective.

The conclusion asserts the single-object `IsIntegralCanonicalModel` — including
the extension property — at the finite level `H_{2p}`, which is false for real
non-compact targets (audit item 1).  The corrected statement is
`Va3Lemma623SourceFaithfulTransferTheorem` (`RequestProject.Conditional.FiniteLevelOfICM`),
which this one implies. -/
structure Va3Lemma623TransferTheorem {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  /-- The implication itself. -/
  apply_theorem :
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
        B.IsIntegralCanonicalModel D.targetGroup
          D.targetFiniteAdelicLevel D.targetDatum
          (S.reflexField D.targetDatum) D.targetPrime
          (D.targetNormalizationModel
            (D.targetGenericToBaseChange D.targetGenericFunctoriality))

/-! ## 8. The corrected preabelian endpoint -/

/-- **GST §8.2.4 on the corrected carrier.**

From the corrected transfer data and the one named external theorem one
obtains, for the actual represented groups, actual reflex primes and actual
schemes involved:

* the actual inclusion `E(G₁,X₁) ≤ E(G₂,X₂)` of actual number fields, *proved*
  from the actual identification `E(G₁,X₁) = E(G,X)`;
* an actual scheme `M₂` over the actual `Spec O_(v₂)`, an actual open **and**
  closed immersion `U ↪ M_{O_(v₂)}` (Mathlib's actual `IsOpenImmersion` and
  `IsClosedImmersion`), and an actual morphism `M₂ ⟶ U` which is a pro-étale
  cover — claim (i) of the source;
* `M₂` realizes the actual normalization of `M_{O_(v₂)}` in `Sh(G₂,X₂)/H_{2p}`
  and is an integral canonical model of `(G₂,X₂,H_{2p},v₂)` — claim (ii);
* the actual `AlgebraicGeometry.Smooth`ness of `M₂` over `Spec O_(v₂)`,
  *derived* from the concrete ICM witness in (ii).

Classification: TYPE_FAITHFUL_BLUEPRINT.  It is not TYPE_EXACT: canonical
Shimura varieties and their cited finite-map functoriality theorem, plus the
strict-henselian component/descent transfer theorem itself, are external.
Pro-étaleness, target normalization, and ICM properties are concrete. What has been removed is the
`BARE_PROP_PLACEHOLDER` architecture: there is no `Prop` field with a witness
anywhere in the carrier, and every external predicate is indexed by actual
mathematical objects. -/
theorem gst_8_2_4_preabelian_transfer {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (Tr : Va3Lemma623TransferTheorem D) :
    (S.reflexField D.hodgeCover.coverDatum).field ≤ (S.reflexField D.targetDatum).field ∧
      ∃ (M₂ : IntegralModelScheme D.targetPrime.localRing) (U : Scheme.{0})
        (i : U ⟶ D.baseModelOverTargetPrime.carrier) (n : M₂.carrier ⟶ U)
        (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
          D.baseModelOverTargetPrime.carrier),
        IsOpenImmersion i ∧ IsClosedImmersion i ∧
          ProEtale.IsVasiuProEtaleCover n ∧
          SchemeNormalization.IsNormalizationOfIn g.hom (n ≫ i) ∧
          B.IsIntegralCanonicalModel D.targetGroup
            D.targetFiniteAdelicLevel D.targetDatum
            (S.reflexField D.targetDatum) D.targetPrime M₂ ∧
          Smooth M₂.structureMorphism := by
  refine ⟨D.coverReflexField_le_target, ?_⟩
  let g := D.targetGenericToBaseChange D.targetGenericFunctoriality
  obtain ⟨U, i, n, hopen, hpro, hfactor, hicm⟩ :=
    Tr.apply_theorem D.coverModel_proEtale D.coverReflexField_eq D.baseReflexField_le
      D.coverDerivedIdentification_isIso D.derivedIsogeny_isCentralIsogeny
  have hcompIntegral : IsIntegralHom (n ≫ i) := by
    rw [hfactor]
    exact D.targetNormalizationMorphism_integral g
  have hclosed : IsClosedImmersion i :=
    isClosedImmersion_of_isOpenImmersion_of_surjective_of_comp_isIntegral
      n i hopen hpro.surjective hcompIntegral
  refine ⟨D.targetNormalizationModel g, U, i, n, g, hopen, hclosed, hpro, ?_, hicm,
    B.icm_smooth hicm⟩
  rw [hfactor]
  exact D.targetNormalization_isNormalization g

/-- Weak structural consequences of the corrected transfer carrier.

Every inhabitant supplies a finite-type coordinate Hopf algebra, a
finite-dimensional reflex field, a prime, schemes with structure morphisms,
and a smooth base model.  These conclusions rule out the literal
all-`PUnit`/all-`True` encoding, but they are not an anti-degeneracy theorem:
the represented satisfiability model below uses a trivial group, a point model,
and identity maps.  Mathematical nontriviality is imposed separately by
`HonestM1Witness`. -/
theorem CorrectedPreabelianTransferData.actual_content {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Algebra.FiniteType ℚ D.targetGroup.Coord ∧
      FiniteDimensional ℚ (S.reflexField D.targetDatum).field ∧
      D.targetPrime.prime.IsPrime ∧
      Smooth D.baseModel.structureMorphism ∧
      D.coverNormalization ≫ D.baseModel.structureMorphism = D.coverModel.structureMorphism :=
  ⟨D.targetGroup.finiteTypeCoord, (S.reflexField D.targetDatum).finiteDimensional,
    D.targetPrime.isPrime, D.baseModel_smooth, D.coverNormalization_over⟩

/-! ## 9. Satisfiability probe using represented objects

The old carrier could be inhabited by selecting `PUnit` for every type and
`True` for every proposition.  The model below instead supplies represented
schemes, a prime ideal, a localization, and etale transitions, reusing the
represented good-Hodge-cover model of Job B.  It is deliberately degenerate
and proves only that the corrected interface is satisfiable; it does not prove
the anti-vacuity conditions required by `HonestM1Witness`. -/

namespace RepresentedPreabelianTransferModel

open RepresentedHodgeCoverModel

/-- The actual prime of the actual reflex field `ℚ` used by the model. -/
noncomputable def prime : ReflexPrimeDatum ReflexNumberField.rat :=
  ReflexPrimeDatum.some ReflexNumberField.rat

/-- **The interpreted model-geometry boundary.**

The external generic Shimura variety is chosen concretely as the actual generic base
  `Spec Frac(O_(w))`, with the smooth healthy-regular test class.  Consequently
  `IsIntegralCanonicalModel` is the repository's concrete generic-fibre and
  extension-property predicate; it is no longer interpreted by this boundary.

Every *actual* notion used by the carrier (smoothness, étaleness, open and
closed immersions, the schemes themselves, the prime, the localization) still
has to be exhibited. -/
noncomputable def geometryBoundary : ModelGeometryBoundary.{0} shimuraBoundary where
  healthyRegularTestClass := fun _ w =>
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  genericShimuraVariety := fun _ _ _ _ w =>
    { testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
      carrier := ICMGeometry.genericBase w.localRing
      structureMorphism := 𝟙 _ }
  genericShimuraVariety_testClass := by
    intros
    rfl
  finiteMapFunctoriality := by
    intro G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂ f
    haveI : IsIso (Limits.pullback.snd (𝟙 (ICMGeometry.genericBase v₂.localRing))
        f.genericBaseMap) := by
      infer_instance
    exact
      { hom := inv (Limits.pullback.snd
          (𝟙 (ICMGeometry.genericBase v₂.localRing)) f.genericBaseMap)
        commutes := by simp
        integral := by infer_instance }

noncomputable def targetDerivedEmbedding :
    AffineGroupHopf.Hom
      (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup G :=
  (AffineGroupHopf.ClosedSubgroup.whole G).inclusion

theorem targetDerivedEmbedding_isClosedImmersion :
    Function.Surjective targetDerivedEmbedding :=
  AffineGroupHopf.ClosedSubgroup.inclusion_isClosedImmersion _

noncomputable def targetDerivedImage : G.ClosedSubgroup :=
  DerivedImageData.image targetDerivedEmbedding
    targetDerivedEmbedding_isClosedImmersion

noncomputable def targetDerivedIso :
    AffineGroupHopf.Hom
      (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup
      targetDerivedImage.toAffineGroup :=
  DerivedImageData.identification targetDerivedEmbedding
    targetDerivedEmbedding_isClosedImmersion

theorem targetDerivedIso_isIso : targetDerivedIso.IsIsomorphism :=
  DerivedImageData.identification_isIso targetDerivedEmbedding
    targetDerivedEmbedding_isClosedImmersion

/-- **The corrected preabelian transfer data, inhabited by actual objects.**

The reflex fields are actual number fields, the prime is an actual prime ideal
of the actual ring of integers `𝓞 ℚ`, `O_(v)` is an actual localization, the
models are the actual affine schemes `Spec O_(v)` with their actual identity
structure morphisms, the finite-level tower has actual identity transitions
(actually étale), the groups are actual Hopf objects and the levels actual
subgroups of actual point groups.

Note that `geometryBoundary.icm_smooth` is now a theorem of the concrete ICM
definition: the model must exhibit the actual generic-fibre isomorphism and
extension property. -/
noncomputable def data :
    CorrectedPreabelianTransferData 5 prime_five shimuraBoundary embeddingBoundary
      geometryBoundary where
  hodgeCover := RepresentedHodgeCoverModel.data
  targetGroup := G
  targetDatum := PUnit.unit
  targetIsShimuraPair := trivial
  targetToBase := AffineGroupHopf.Hom.id G
  targetToBase_mapsDatum := trivial
  coverDerivedEmbedding := targetDerivedEmbedding
  coverDerivedEmbedding_isClosedImmersion := targetDerivedEmbedding_isClosedImmersion
  coverDerivedToBase_isCentralIsogeny := by
    let φ := (AffineGroupHopf.ClosedSubgroup.whole
        RepresentedHodgeCoverModel.data.adjointGroup).factorMap
      (AffineGroupHopf.Hom.comp (AffineGroupHopf.Hom.id G)
        targetDerivedEmbedding)
      (by
        intro a ha
        rw [AffineGroupHopf.ClosedSubgroup.whole_ideal,
          HopfIdeal.bot_toIdeal, Ideal.mem_bot] at ha
        rw [ha, map_zero])
    change φ.IsCentralIsogeny
    have hsource : Function.Surjective
        (algebraMap ℚ
          RepresentedHodgeCoverModel.data.coverDerived.toAffineGroup.Coord) :=
      AffineGroupHopf.ClosedSubgroup.algebraMap_toAffineGroup_surjective
        RepresentedHodgeCoverModel.data.coverDerived algebraMap_G_surjective
    have htarget : Function.Surjective
        (algebraMap ℚ
          (AffineGroupHopf.ClosedSubgroup.whole
            RepresentedHodgeCoverModel.data.adjointGroup).toAffineGroup.Coord) :=
      AffineGroupHopf.ClosedSubgroup.algebraMap_toAffineGroup_surjective
        _ algebraMap_G_surjective
    refine ⟨hasCentralFiniteFlatKernel_of_algebraMap_surjective φ hsource,
      AffineGroupHopf.Hom.IsFppfSurjective.of_coord_bijective ?_⟩
    constructor
    · intro a b hab
      obtain ⟨r, rfl⟩ := htarget a
      obtain ⟨s, rfl⟩ := htarget b
      have hrs : r = s := by
        have h := congrArg
          (Bialgebra.counitAlgHom ℚ
            RepresentedHodgeCoverModel.data.coverDerived.toAffineGroup.Coord) hab
        simpa using! h
      rw [hrs]
    · intro a
      obtain ⟨r, rfl⟩ := hsource a
      exact ⟨algebraMap ℚ
        (AffineGroupHopf.ClosedSubgroup.whole
          RepresentedHodgeCoverModel.data.adjointGroup).toAffineGroup.Coord r,
        ((φ : (AffineGroupHopf.ClosedSubgroup.whole
          RepresentedHodgeCoverModel.data.adjointGroup).toAffineGroup.Coord →ₐ[ℚ]
          (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord).commutes r)⟩
  targetIntegralModel := integralModel
  targetIntegralModel_isUnramifiedAtP := integralModel_isUnramified
  targetPAdicLevel := PAdicLevel.top
  targetPAdicLevel_isHyperspecial := by
    ext x
    simp [PAdicLevel.top, IntegralModelAtP.padicIntegralLevel]
    refine ⟨1, ?_⟩
    exact (subsingleton_G_points _).elim _ _
  targetAwayFromPLevel := AwayFromPLevel.top
  targetFiniteAdelicLevel := FiniteAdelicLevel.top
  targetToBasePAdicLevelCompatibility := by
    simp [PAdicLevel.MapsTo, PAdicLevel.top, RepresentedHodgeCoverModel.data]
    -- Mathlib Dec 2026: `simp` no longer closes `map f ⊤ ≤ ⊤` here.
    all_goals exact fun x _ => Subgroup.mem_top x
  targetToBaseAwayFromPLevelCompatibility := by
    simp [AwayFromPLevel.MapsTo, AwayFromPLevel.top, RepresentedHodgeCoverModel.data]
    -- Mathlib Dec 2026: `simp` no longer closes `map f ⊤ ≤ ⊤` here.
    all_goals exact fun x _ => Subgroup.mem_top x
  targetToBaseFiniteAdelicLevelCompatibility := by
    simp [FiniteAdelicLevel.MapsTo, FiniteAdelicLevel.top,
      RepresentedHodgeCoverModel.data]
    -- Mathlib Dec 2026: `simp` no longer closes `map f ⊤ ≤ ⊤` here.
    all_goals exact fun x _ => Subgroup.mem_top x
  targetToCover := AffineGroupHopf.Hom.id G
  targetToCover_mapsDatum := trivial
  targetToCover_coverDerivedEmbedding_commutes := by
    apply AffineGroupHopf.Hom.ext
    intro x
    obtain ⟨r, rfl⟩ := algebraMap_G_surjective x
    exact ((((AffineGroupHopf.Hom.comp (AffineGroupHopf.Hom.id G)
        targetDerivedEmbedding) :
          G.Coord →ₐc[ℚ]
            (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord) :
          G.Coord →ₐ[ℚ]
            (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord).commutes r).trans
      (((((AffineGroupHopf.ClosedSubgroup.whole G).inclusion) :
          G.Coord →ₐc[ℚ]
            (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord) :
          G.Coord →ₐ[ℚ]
            (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord).commutes r).symm
  targetToCoverPAdicLevelCompatibility := by
    simp [PAdicLevel.MapsTo, PAdicLevel.top, RepresentedHodgeCoverModel.data]
    -- Mathlib Dec 2026: `simp` no longer closes `map f ⊤ ≤ ⊤` here.
    all_goals exact fun x _ => Subgroup.mem_top x
  targetToCoverAwayFromPLevelCompatibility := by
    simp [AwayFromPLevel.MapsTo, AwayFromPLevel.top, RepresentedHodgeCoverModel.data]
    -- Mathlib Dec 2026: `simp` no longer closes `map f ⊤ ≤ ⊤` here.
    all_goals exact fun x _ => Subgroup.mem_top x
  targetToCoverFiniteAdelicLevelCompatibility := by
    simp [FiniteAdelicLevel.MapsTo, FiniteAdelicLevel.top,
      RepresentedHodgeCoverModel.data]
    -- Mathlib Dec 2026: `simp` no longer closes `map f ⊤ ≤ ⊤` here.
    all_goals exact fun x _ => Subgroup.mem_top x
  toricReflexField_le_adjoint := le_rfl
  baseReflexField_le := le_rfl
  basePrime := prime
  baseModel := IntegralModelScheme.affine _
  baseGenericIso := ICMGeometry.idGenericIso _
  baseModel_isSmoothIntegralModel := (ICMGeometry.isIntegralCanonicalModel_id
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).toIsSmoothIntegralModel
  baseModel_allLevelEP := ⟨ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (ICMGeometry.isIntegralCanonicalModel_id
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).extensionProperty⟩
  baseTower := FiniteLevelTower.const _
  coverModel := IntegralModelScheme.affine _
  coverGenericToBaseModel := genericInclusionMap prime.localRing
  coverNormalization := 𝟙 _
  coverNormalization_over := Category.id_comp _
  coverNormalization_isNormalization := by
    simpa [IntegralModelScheme.affine] using!
      (genericInclusion_isNormalization_id prime.localRing)
  coverModel_proEtale := ProEtale.isVasiuProEtaleCover_id _
  coverGenericIso := ICMGeometry.idGenericIso _
  coverModel_isSmoothIntegralModel := (ICMGeometry.isIntegralCanonicalModel_id
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).toIsSmoothIntegralModel
  coverAllLevel := ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (ICMGeometry.isIntegralCanonicalModel_id
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).extensionProperty
  coverAllLevel_healthy := by
    change Smooth (𝟙 _ ≫ _)
    rw [Category.id_comp]
    exact (ICMGeometry.isIntegralCanonicalModel_id
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).smooth
  coverAllLevel_integral := by
    change IsIntegralHom (𝟙 _)
    infer_instance

@[simp]
theorem data_targetPrime : data.targetPrime = prime := by
  simp [CorrectedPreabelianTransferData.targetPrime, data]

/-- In the represented reflexive case the arithmetic local-ring extension
`O_(v) ⟶ O_(v₂)` used by the target base change is the canonical
equivalence induced by the equality of the two prime records. -/
theorem data_localizationHom :
    data.localizationHom =
      (ReflexPrimeDatum.localRingEquivOfEq data_targetPrime.symm).toRingHom := by
  exact ReflexPrimeDatum.localizationHom_eq_localRingEquivOfEq
    data.baseReflexField_le data_targetPrime.symm data.targetPrime_liesOver

/-- Consequently the projection from the actual target-prime base change back
to the base model is an isomorphism. This is the first geometric reduction of
the Va3 transfer theorem in its identity/reflexive case. -/
theorem data_baseModelOverTargetPrime_projection_isIso :
    IsIso (Limits.pullback.fst data.baseModel.structureMorphism
      (Spec.map (CommRingCat.ofHom data.localizationHom))) := by
  haveI : IsIso (Spec.map (CommRingCat.ofHom data.localizationHom)) := by
    rw [data_localizationHom]
    change IsIso (Spec.map
      (ReflexPrimeDatum.localRingEquivOfEq data_targetPrime.symm).toCommRingCatIso.hom)
    infer_instance
  infer_instance

/-- The structure morphism of that reflexive base change is also an
isomorphism: geometrically the base-changed model is again `Spec O_(v)`. -/
theorem data_baseModelOverTargetPrime_structure_isIso :
    IsIso data.baseModelOverTargetPrime.structureMorphism := by
  change IsIso (Limits.pullback.snd data.baseModel.structureMorphism
    (Spec.map (CommRingCat.ofHom data.localizationHom)))
  haveI : IsIso data.baseModel.structureMorphism := by
    change IsIso (𝟙 (Spec (CommRingCat.of prime.localRing)))
    infer_instance
  infer_instance

/-- Generic Shimura functoriality in the represented reflexive case.  Since
both represented Shimura varieties are their generic arithmetic bases, the
required morphism is the inverse of the second projection from the pullback
of the identity map. -/
noncomputable def data_targetGenericFunctoriality :
    data.TargetGenericFunctoriality := by
  haveI : IsIso (Limits.pullback.snd
      data.baseGenericShimuraVariety.structureMorphism data.genericBaseMap) := by
    change IsIso (Limits.pullback.snd (𝟙 _) data.genericBaseMap)
    infer_instance
  exact
    { hom := inv (Limits.pullback.snd
      data.baseGenericShimuraVariety.structureMorphism data.genericBaseMap)
      commutes := by
        change inv (Limits.pullback.snd (𝟙 _) data.genericBaseMap) ≫
            Limits.pullback.snd (𝟙 _) data.genericBaseMap = 𝟙 _
        simp
      integral := by infer_instance }

/-- The identity/reflexive transfer case has an actual map from the target
generic Shimura variety into the target-prime base change. It is obtained by
the generic inclusion followed by the inverse of the base-change structure
isomorphism, rather than supplied as an external witness. -/
noncomputable def data_targetGenericToBaseChange : GenericToModelMap
    data.targetGenericShimuraVariety.carrier
    data.baseModelOverTargetPrime.carrier := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  exact
    { hom := (genericInclusionMap data.targetPrime.localRing).hom ≫
        inv data.baseModelOverTargetPrime.structureMorphism
      quasiCompact := by infer_instance
      quasiSeparated := by infer_instance }

/-- The constructed target generic map lies over the ordinary inclusion of
the fraction-field point into `Spec O_(v)`. -/
theorem data_targetGenericToBaseChange_over :
    data_targetGenericToBaseChange.hom ≫
        data.baseModelOverTargetPrime.structureMorphism =
      (genericInclusionMap data.targetPrime.localRing).hom := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  simp [data_targetGenericToBaseChange]

/-- The generic morphism constructed by the finite-map functoriality boundary
is the previously verified reflexive generic morphism.  This identifies the
source-functorial construction with the normalization calculation used by the
represented Va3 theorem. -/
theorem data_targetGenericToBaseChange_fromFunctoriality :
    data.targetGenericToBaseChange data.targetGenericFunctoriality =
      data_targetGenericToBaseChange := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  apply GenericToModelMap.ext
  apply (cancel_mono data.baseModelOverTargetPrime.structureMorphism).mp
  rw [data.targetGenericToBaseChange_over]
  change (𝟙 _) ≫ ICMGeometry.genericInclusion data.targetPrime.localRing = _
  rw [Category.id_comp, data_targetGenericToBaseChange_over]
  rfl

/-- In the reflexive identity case, the target-prime base-changed model is
itself the relative normalization of its target generic fibre. This is the
normalization clause of Va3 Lemma 6.2.3, obtained by transporting the
integrally-closed DVR calculation across the base-change isomorphism. -/
theorem data_targetNormalization_isNormalization :
    SchemeNormalization.IsNormalizationOfIn data_targetGenericToBaseChange.hom
      (𝟙 data.baseModelOverTargetPrime.carrier) := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  let f := data.baseModelOverTargetPrime.structureMorphism
  have h := SchemeNormalization.IsNormalizationOfIn.postcompose_iso
    (genericInclusionMap data.targetPrime.localRing).hom
    (genericInclusion_isNormalization_id data.targetPrime.localRing) (asIso f).symm
  have h' := SchemeNormalization.IsNormalizationOfIn.precompose_iso
    data_targetGenericToBaseChange.hom h (asIso f)
  simpa [data_targetGenericToBaseChange, f] using! h'

/-- The generic fibre of the reflexive target-prime base change is actually
isomorphic to the represented target Shimura variety `Spec Frac(O_(v))`. -/
noncomputable def data_targetGenericIso :
    ICMGeometry.genericFibre data.baseModelOverTargetPrime.structureMorphism ≅
      data.targetGenericShimuraVariety.carrier := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  change ICMGeometry.genericFibre data.baseModelOverTargetPrime.structureMorphism ≅
    ICMGeometry.genericBase data.targetPrime.localRing
  exact ICMGeometry.genericIsoOfModelIso
    (ICMGeometry.idGenericIso data.targetPrime.localRing)
    (asIso data.baseModelOverTargetPrime.structureMorphism).symm
    (by simp [ICMGeometry.baseScheme])

/-- The reflexive target-prime base change is an actual integral canonical
model. Its extension property is transported from the identity model along
the structure isomorphism. -/
theorem data_baseModelOverTargetPrime_isICM :
    geometryBoundary.IsIntegralCanonicalModel data.targetGroup
      data.targetFiniteAdelicLevel data.targetDatum
      (shimuraBoundary.reflexField data.targetDatum) data.targetPrime
      data.baseModelOverTargetPrime := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  refine ⟨data_targetGenericIso, ?_⟩
  exact ICMGeometry.IsIntegralCanonicalModel.of_iso
    (ICMGeometry.isIntegralCanonicalModel_id
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass data.targetPrime.localRing))
    (asIso data.baseModelOverTargetPrime.structureMorphism).symm
    (by simp [ICMGeometry.baseScheme])

/-- **A proved Va3 6.2.3 transfer theorem for the reflexive represented
datum.** The target normalization, pro-étale cover, open-closed locus, and
integral canonical model are all the actual reflexive base change. Thus this
instance no longer consumes the external transfer theorem boundary. -/
noncomputable def transferTheorem : Va3Lemma623TransferTheorem data where
  apply_theorem := by
    intro _ _ _ _ _
    rw [data_targetGenericToBaseChange_fromFunctoriality]
    let g := data_targetGenericToBaseChange
    obtain ⟨e, he⟩ := data_targetNormalization_isNormalization
    refine ⟨data.baseModelOverTargetPrime.carrier, 𝟙 _, e.inv, ?_⟩
    refine ⟨by infer_instance,
      ProEtale.isVasiuProEtaleCover_of_iso e.symm
        (ProEtale.isVasiuProEtaleCover_id _), ?_, ?_⟩
    · change e.inv ≫ 𝟙 _ = (data.targetNormalizationData g).nu
      rw [Category.comp_id]
      apply (cancel_epi e.hom).mp
      simpa [g] using! he.symm
    · exact ModelGeometryBoundary.IsIntegralCanonicalModel.of_iso geometryBoundary
        data_baseModelOverTargetPrime_isICM e (by
          change e.hom ≫ (data.targetNormalizationData g).nu ≫
              data.baseModelOverTargetPrime.structureMorphism =
            data.baseModelOverTargetPrime.structureMorphism
          rw [← Category.assoc, show e.hom ≫ (data.targetNormalizationData g).nu = 𝟙 _ by
            simpa [g] using! he, Category.id_comp])

/-- The corrected GST/Va3 endpoint for the represented datum follows with no
external transfer-theorem argument. -/
noncomputable def represented_transfer_conclusion :=
  gst_8_2_4_preabelian_transfer data transferTheorem

/-- **The endpoint applies to actual objects.**  Anti-vacuity witness for
`gst_8_2_4_preabelian_transfer`: the corrected carrier is inhabited, so the
endpoint is not a statement about an empty type, and the actual smoothness
conclusion is actually available. -/
theorem endpoint_holds :
    ∃ D : CorrectedPreabelianTransferData 5 prime_five shimuraBoundary embeddingBoundary
        geometryBoundary,
      Smooth D.baseModel.structureMorphism :=
  ⟨data, data.baseModel_smooth⟩

/-! ### The concrete predicates are restrictive

The two theorems below show that the concrete pro-étale and ICM definitions
each reject actual objects.
The witness is the actual empty scheme `Spec 0` over the actual `Spec ℚ` and
over the actual `Spec O_(v)`. -/

/-- The actual morphism `Spec 0 ⟶ Spec ℚ` of actual schemes: the source is the
actual empty scheme, so this morphism is actually not surjective. -/
noncomputable def emptyToRat : Spec (CommRingCat.of PUnit.{1}) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.punitIsTerminal.from (CommRingCat.of ℚ))

/-- `Spec 0 ⟶ Spec ℚ` is actually not surjective: its source has no points and
its target has one. -/
theorem not_surjective_emptyToRat : ¬ Surjective emptyToRat := by
  intro h
  obtain ⟨y⟩ := (inferInstance : Nonempty ↥(Spec (CommRingCat.of ℚ)))
  obtain ⟨x, -⟩ := h.1 y
  exact (inferInstance : IsEmpty ↥(Spec (CommRingCat.of PUnit.{1}))).elim x

/-- **The concrete pro-étale predicate is not `True`.** There is an actual
morphism of actual schemes that it rejects. -/
theorem vasiuProEtaleCover_not_trivial :
    ¬ ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), ProEtale.IsVasiuProEtaleCover f :=
  fun h => not_surjective_emptyToRat (h emptyToRat).surjective

/-- The actual model over `Spec O_(v)` whose carrier is the actual empty scheme
`Spec 0`. -/
noncomputable def emptyModel : IntegralModelScheme prime.localRing where
  carrier := Spec (CommRingCat.of PUnit.{1})
  structureMorphism := Spec.map (CommRingCat.punitIsTerminal.from (CommRingCat.of prime.localRing))

/-- **The interpreted integral-canonical-model predicate is not `True`.**  The
actual empty model over the actual `Spec O_(v)` is actually rejected by it:
its carrier has no points, while `Spec O_(v)` has at least one. -/
theorem geometryBoundary_isIntegralCanonicalModel_not_trivial :
    ¬ ∀ M : IntegralModelScheme prime.localRing,
        geometryBoundary.IsIntegralCanonicalModel G FiniteAdelicLevel.top
          PUnit.unit ReflexNumberField.rat prime M := by
  intro h
  obtain ⟨e, he⟩ := h emptyModel
  obtain ⟨y⟩ := (inferInstance : Nonempty ↥(Spec (CommRingCat.of prime.localRing)))
  obtain ⟨x, -⟩ := he.surjective.1 y
  exact (inferInstance : IsEmpty ↥(Spec (CommRingCat.of PUnit.{1}))).elim x

end RepresentedPreabelianTransferModel

/-! ## 10. Regression guards for the inversion

The corrected carrier must not silently regrow the bare-`Prop` vocabulary of
`CorrectedPreabelianSourceData`.  The fixtures below record, as checked error
messages, that the replaced fields do not exist on the new structure. -/

section InversionRegression

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.SourceNormalization`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.SourceNormalization

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.TargetNormalization`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.TargetNormalization

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.LowerIntegralModel`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.LowerIntegralModel

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.SourceReflexFieldIdentification`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.SourceReflexFieldIdentification

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.TargetReflexFieldIdentification`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.TargetReflexFieldIdentification

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.SourceHyperspecialIdentification`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.SourceHyperspecialIdentification

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.TargetHyperspecialIdentification`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.TargetHyperspecialIdentification

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.FiniteLevel`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.FiniteLevel

end InversionRegression

end VasiuICM

#print axioms VasiuICM.gst_8_2_4_preabelian_transfer
#print axioms VasiuICM.CorrectedPreabelianTransferData.actual_content
#print axioms VasiuICM.SchemeConnectedComponentIsoOver.symm
#print axioms VasiuICM.RepresentedPreabelianTransferModel.endpoint_holds
#print axioms
  VasiuICM.RepresentedPreabelianTransferModel.vasiuProEtaleCover_not_trivial
#print axioms
  VasiuICM.RepresentedPreabelianTransferModel.geometryBoundary_isIntegralCanonicalModel_not_trivial
