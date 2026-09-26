import RequestProject.Conditional.CorrectedPreabelianTransferSourceData

/-!
# R6 corrected preabelian transfer regression

This fixture checks the actual-object consequences already available before the
single external Va3/Va6 transfer theorem: smoothness, centrality of the
derived-isogeny kernel, and the pro-étale upgrade for a surjective étale tower
transition.
-/

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory

theorem corrected_transfer_exposes_actual_content
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Algebra.FiniteType ℚ D.targetGroup.Coord ∧
      FiniteDimensional ℚ (S.reflexField D.targetDatum).field ∧
      D.targetPrime.prime.IsPrime ∧
      Smooth D.baseModel.structureMorphism ∧
      (D.coverNormalization ≫ D.baseModel.structureMorphism =
        D.coverModel.structureMorphism) :=
  D.actual_content

theorem corrected_transfer_kernel_is_central
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    (AffineGroupHopf.Hom.kernel D.derivedIsogeny).IsCentral :=
  D.derivedIsogeny_kernel_isCentral

theorem corrected_transfer_reflex_field_inclusion_is_derived
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    (S.reflexField D.hodgeCover.coverDatum).field ≤
      (S.reflexField D.targetDatum).field :=
  D.coverReflexField_le_target

theorem corrected_transfer_target_to_base_is_actual_finite_quadruple_map
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Nonempty (FiniteShimuraQuadrupleMap S
      D.targetGroup D.hodgeCover.adjointGroup
      D.targetDatum D.hodgeCover.adjointDatum
      D.targetFiniteAdelicLevel
      D.hodgeCover.adjointFiniteAdelicLevel
      D.targetPrime D.basePrime) :=
  ⟨D.targetToBaseFiniteMap⟩

theorem corrected_transfer_finite_map_derived_square_commutes
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.comp D.targetToBase D.targetDerived.inclusion =
      AffineGroupHopf.Hom.comp D.baseDerived.inclusion D.derivedIsogeny :=
  D.targetToBaseFiniteMap.tripleMap.derivedMap_commutes

theorem corrected_transfer_va3_comparison_is_actual_finite_quadruple_map
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Nonempty (FiniteShimuraQuadrupleMap S
      D.targetGroup D.hodgeCover.coverGroup
      D.targetDatum D.hodgeCover.coverDatum
      D.targetFiniteAdelicLevel
      D.hodgeCover.coverFiniteAdelicLevel
      D.targetPrime D.coverPrime) :=
  ⟨D.targetToCoverFiniteMap⟩

theorem corrected_transfer_va3_comparison_derived_map_is_the_carried_inverse
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.targetToCoverFiniteMap.tripleMap.derivedMap =
      D.coverDerivedIdentification_isIso.inv :=
  rfl

theorem corrected_transfer_va3_generic_comparison_is_constructed_and_integral
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.targetToCoverGenericFunctoriality.hom := by
  infer_instance

theorem corrected_transfer_generic_functoriality_is_constructed_and_integral
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.targetGenericFunctoriality.hom := by
  infer_instance

theorem corrected_transfer_common_strict_henselization_has_actual_properties
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (H : Va3CommonStrictHenselization D) :
    Etale D.arithmeticBaseMap.baseMap ∧
      Flat H.targetBase.baseMap ∧ Surjective H.targetBase.baseMap ∧
      HenselianLocalRing H.carrier ∧
      IsSepClosed (IsLocalRing.ResidueField H.carrier) ∧
      Smooth H.sourceModel.structureMorphism :=
  ⟨H.reflexPrimeMap_etale, inferInstance, inferInstance, inferInstance,
    inferInstance, H.sourceModel_smooth⟩

theorem corrected_transfer_connected_component_is_genuine
    {X : Scheme.{0}} (C : SchemeConnectedComponent X) :
    _root_.IsConnected (Set.range C.inclusion.base) ∧
      IsClopen (Set.range C.inclusion.base) :=
  ⟨C.range_isConnected, C.range_isClopen⟩

theorem corrected_transfer_galois_base_is_actual_finite_etale_quotient
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    IsFinite E.base.baseMap ∧ Etale E.base.baseMap ∧
      Surjective E.base.baseMap ∧ Function.Injective E.action ∧
      FiniteLevel.IsFiniteLevelQuotient E.action ⊤ E.base.baseMap :=
  ⟨inferInstance, inferInstance, inferInstance, E.action_faithful,
    E.base_isQuotient⟩

theorem corrected_transfer_galois_source_model_ep_is_derived
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData) :
    ICMGeometry.HasExtensionProperty A.testClass
      E.sourceModel.structureMorphism :=
  E.sourceModel_extensionProperty A

theorem corrected_transfer_galois_source_model_is_icm_after_base_change
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData) :
    let e := Classical.choose D.coverModel_isFiniteLevelModel
    ICMGeometry.IsIntegralCanonicalModel A.testClass
      E.sourceModel.structureMorphism
      (Limits.pullback.snd D.coverGenericShimuraVariety.structureMorphism
        E.sourceBase.genericMap)
      (ICMBaseChange.baseChangeGenericIso E.sourceBase e
        (Classical.choose_spec D.coverModel_isFiniteLevelModel).genericIso_over) :=
  E.sourceModel_isICM A

theorem corrected_transfer_galois_generic_semilinear_map_extends_uniquely
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group)
    (u : ICMGeometry.genericFibre
          (E.twistedSourceComponentStructure C σ) ⟶
        ICMGeometry.genericFibre E.sourceModel.structureMorphism)
    (hu : u ≫ ICMGeometry.genericFibreStruct
          E.sourceModel.structureMorphism =
        ICMGeometry.genericFibreStruct
          (E.twistedSourceComponentStructure C σ)) :
    ∃! f : {f : C.carrier ⟶ E.sourceModel.carrier //
        f ≫ E.sourceModel.structureMorphism =
          E.twistedSourceComponentStructure C σ},
      ICMGeometry.genericFibreMap f.1 f.2 = u :=
  E.extendGenericSemilinearMap A C σ u hu

theorem corrected_transfer_galois_source_component_has_actual_descent_datum
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : Va3GaloisComponentDescentDatum D E) :
    (∀ σ : E.group,
      (A.action σ).toHom ≫ A.sourceComponent.inclusion ≫
          E.sourceModel.structureMorphism =
        A.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
          (E.action σ).toHom) ∧
      ∀ x : A.sourceComponent.carrier,
        ∃ U : A.sourceComponent.carrier.Opens, IsAffineOpen U ∧
          ∀ σ : E.group, (A.action σ).toHom.base x ∈ U :=
  ⟨A.semilinear, A.orbit_hasAffineOpen⟩

theorem corrected_transfer_mumford_boundary_only_descends_actual_component
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (T : Va3MumfordGaloisEffectivityTheorem D)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : Va3GaloisComponentDescentDatum D E) :
    Nonempty (Va3EffectiveGaloisComponentDescent A) :=
  ⟨T.effectivity E A⟩

theorem corrected_transfer_generic_component_comparison_is_induced_by_finite_map
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E) :
    C.comparison.iso.hom ≫ C.coverComponent.inclusion =
        C.targetComponent.inclusion ≫ E.genericComparisonOverExtension ∧
      (∀ Z : SchemeConnectedComponent (C.comparisonBase.pullbackAlong
          (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct)),
        geometrically (fun X : Scheme.{0} => ConnectedSpace X)
          (Z.inclusion ≫ C.comparisonBase.structMap
            (C.coverComponent.inclusion ≫
              E.coverGenericOverExtensionStruct))) :=
  ⟨C.comparison.commutes, C.coverComponentOverK0_geometricallyConnected⟩

theorem corrected_transfer_generic_component_action_is_constructed
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E) :
    (C.targetComponentBaseChangeIso.hom ≫ C.targetComponent.inclusion =
        E.targetComponentOverExtensionMap C.targetComponentOverBase) ∧
      (∀ σ : E.group,
        (C.coverAction σ).toHom ≫ C.coverComponent.inclusion ≫
            E.coverGenericOverExtensionStruct =
          C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct ≫
            (E.genericAction σ).toHom) :=
  ⟨C.targetComponentBaseChangeIso_commutes, C.coverAction_semilinear⟩

theorem corrected_transfer_source_integral_component_action_extends_by_ep
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (I : Va3SourceIntegralComponent D E C)
    (A : E.SourceExtensionData) :
    (I.genericIso.hom ≫ C.coverComponent.inclusion =
      ICMGeometry.genericFibreMap I.sourceComponent.inclusion (by rfl) ≫
        I.ambientGenericIso.hom) ∧
      ∀ sigma : E.group,
        I.genericSemilinearMap sigma ≫
            ICMGeometry.genericFibreStruct E.sourceModel.structureMorphism =
          ICMGeometry.genericFibreStruct
              (E.twistedSourceComponentStructure I.sourceComponent sigma) ∧
        ICMGeometry.genericFibreMap (I.extendedSemilinearMap A sigma).1
            (I.extendedSemilinearMap A sigma).2 =
          I.genericSemilinearMap sigma := by
  refine ⟨I.genericIso_ambient, fun sigma => ⟨?_, ?_⟩⟩
  · exact I.genericSemilinearMap_over sigma
  · exact I.extendedSemilinearMap_generic A sigma

theorem corrected_transfer_ep_extension_preserves_source_component
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (I : Va3SourceIntegralComponent D E C)
    (A : E.SourceExtensionData) :
    ∀ sigma : E.group,
      Set.range (I.extendedSemilinearMap A sigma).1.base ⊆
          Set.range I.sourceComponent.inclusion.base ∧
        I.componentSemilinearMap A sigma ≫ I.sourceComponent.inclusion =
          (I.extendedSemilinearMap A sigma).1 ∧
        I.componentSemilinearMap A sigma ≫
            E.sourceComponentStructure I.sourceComponent =
          E.twistedSourceComponentStructure I.sourceComponent sigma ∧
        ICMGeometry.genericFibreMap (I.componentSemilinearMap A sigma)
            (I.componentSemilinearMap_over A sigma) =
          I.genericSemilinearComponentMap sigma := by
  intro sigma
  exact ⟨I.extendedSemilinearMap_range A sigma,
    I.componentSemilinearMap_inclusion A sigma,
    I.componentSemilinearMap_over A sigma,
    I.componentSemilinearMap_generic A sigma⟩

theorem corrected_transfer_integral_component_galois_action_is_constructed
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (I : Va3SourceIntegralComponent D E C)
    (A : E.SourceExtensionData) :
    (∀ sigma : E.group,
      (I.componentAction A sigma).toHom =
          I.componentSemilinearMap A sigma ∧
        (I.componentAction A sigma).toHom ≫
            I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism =
          I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
            (E.action sigma).toHom) ∧
      I.componentSemilinearMap A 1 = 𝟙 I.sourceComponent.carrier ∧
      ∀ sigma tau : E.group,
        I.componentSemilinearMap A (sigma * tau) =
          I.componentSemilinearMap A tau ≫
            I.componentSemilinearMap A sigma := by
  exact ⟨fun sigma => ⟨I.componentAction_toHom A sigma,
      I.componentAction_semilinear A sigma⟩,
    I.componentSemilinearMap_one A,
    I.componentSemilinearMap_mul A⟩

theorem corrected_transfer_component_action_has_affine_orbits
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (I : Va3SourceIntegralComponent D E C)
    (A : E.SourceExtensionData) (K : I.BaseChangeCompatibility) :
    (∀ sigma : E.group,
      (I.componentAction A sigma).toHom ≫ I.sourceProjection =
        I.sourceProjection) ∧
      ∀ x : I.sourceComponent.carrier,
        ∃ U : I.sourceComponent.carrier.Opens, IsAffineOpen U ∧
          ∀ sigma : E.group, (I.componentAction A sigma).toHom.base x ∈ U :=
  ⟨I.componentAction_sourceProjection A K,
    I.componentAction_orbit_hasAffineOpen A K⟩

theorem corrected_transfer_mumford_effectivity_applies_to_constructed_datum
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (T : Va3MumfordGaloisEffectivityTheorem D)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (I : Va3SourceIntegralComponent D E C)
    (A : E.SourceExtensionData) (K : I.BaseChangeCompatibility) :
    Nonempty (Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :=
  ⟨I.effectiveGaloisComponentDescent T A K⟩

theorem corrected_transfer_effective_component_maps_to_target_ambient
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (I : Va3SourceIntegralComponent D E C)
    (A : E.SourceExtensionData) (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (∀ sigma : E.group,
      (I.componentAction A sigma).toHom ≫ I.toTargetAmbientOverExtension =
        I.toTargetAmbientOverExtension) ∧
      Q.projection ≫ Q.descendedToAmbient I A K =
        I.toTargetAmbientOverExtension ∧
      Q.descendedToAmbient I A K ≫
          D.baseModelOverTargetPrime.structureMorphism =
        Q.descendedComponent.structureMorphism :=
  ⟨I.toTargetAmbientOverExtension_invariant A K,
    Q.projection_descendedToAmbient I A K,
    Q.descendedToAmbient_over I A K⟩

theorem corrected_transfer_descended_generic_component_matches_after_galois_extension
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (I : Va3SourceIntegralComponent D E C)
    (A : E.SourceExtensionData) (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Nonempty
        (Limits.pullback
            (ICMGeometry.genericFibreStruct
              Q.descendedComponent.structureMorphism)
            E.base.genericMap ≅
          E.targetComponentOverExtension C.targetComponentOverBase) ∧
      (Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
          Limits.pullback.snd
            (C.targetComponentOverBase.inclusion ≫
              D.targetGenericShimuraVariety.structureMorphism)
            E.base.genericMap =
        Limits.pullback.snd
          (ICMGeometry.genericFibreStruct
            Q.descendedComponent.structureMorphism)
          E.base.genericMap :=
  ⟨⟨Q.descendedTargetGenericComparisonOverExtension I A K⟩,
    Q.descendedTargetGenericComparisonOverExtension_over I A K⟩

theorem corrected_transfer_descended_generic_component_matches_over_target_field
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (I : Va3SourceIntegralComponent D E C)
    (A : E.SourceExtensionData) (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Nonempty
        (ICMGeometry.genericFibre
            Q.descendedComponent.structureMorphism ≅
          C.targetComponentOverBase.carrier) ∧
      (Q.descendedTargetGenericComparison I A K).hom ≫
          C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism =
        ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism :=
  ⟨⟨Q.descendedTargetGenericComparison I A K⟩,
    Q.descendedTargetGenericComparison_over I A K⟩

theorem corrected_transfer_descended_generic_component_is_generic_ambient_map
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E)
    (I : Va3SourceIntegralComponent D E C)
    (A : E.SourceExtensionData) (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedTargetGenericComparison I A K).hom ≫
        C.targetComponentOverBase.inclusion ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism ≫
        Q.descendedToAmbient I A K :=
  Q.descendedTargetGenericComparison_toAmbient I A K

theorem corrected_transfer_va3_3214_3215_boundary_only_compares_generic_components
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (T : Va3Remarks3214And3215ComponentTheorem D)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    Nonempty (Va3GenericComponentComparison D E) :=
  ⟨T.compare E⟩

theorem corrected_transfer_va3_component_boundary_selects_actual_source_component
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (T : Va3Remarks3214And3215ComponentTheorem D)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    Nonempty (Va3SourceIntegralComponent D E (T.compare E)) :=
  ⟨T.integralComponent E⟩

theorem corrected_transfer_cover_model_smooth_is_derived
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Smooth D.coverModel.structureMorphism :=
  D.coverModel_smooth

theorem corrected_transfer_cover_normalization_is_integral
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.coverNormalization :=
  D.coverNormalization_isIntegralHom

theorem corrected_transfer_cover_normalization_is_surjective
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.coverNormalization :=
  D.coverNormalization_surjective

theorem corrected_transfer_target_prime_model_is_actual_pullback
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.baseModelOverTargetPrime.structureMorphism =
      Limits.pullback.snd D.baseModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom)) := rfl

theorem represented_transfer_reflexive_localization_is_identity :
    RepresentedPreabelianTransferModel.data.localizationHom =
      (ReflexPrimeDatum.localRingEquivOfEq
        RepresentedPreabelianTransferModel.data_targetPrime.symm).toRingHom :=
  RepresentedPreabelianTransferModel.data_localizationHom

theorem represented_transfer_reflexive_base_change_projection_isIso :
    IsIso (Limits.pullback.fst
      RepresentedPreabelianTransferModel.data.baseModel.structureMorphism
      (Spec.map (CommRingCat.ofHom
        RepresentedPreabelianTransferModel.data.localizationHom))) :=
  RepresentedPreabelianTransferModel.data_baseModelOverTargetPrime_projection_isIso

theorem represented_transfer_reflexive_base_change_structure_isIso :
    IsIso RepresentedPreabelianTransferModel.data.baseModelOverTargetPrime.structureMorphism :=
  RepresentedPreabelianTransferModel.data_baseModelOverTargetPrime_structure_isIso

theorem represented_transfer_reflexive_target_generic_map_is_over_base :
    RepresentedPreabelianTransferModel.data_targetGenericToBaseChange.hom ≫
        RepresentedPreabelianTransferModel.data.baseModelOverTargetPrime.structureMorphism =
      (genericInclusionMap
        RepresentedPreabelianTransferModel.data.targetPrime.localRing).hom :=
  RepresentedPreabelianTransferModel.data_targetGenericToBaseChange_over

theorem corrected_transfer_exposes_derived_point_equivalence
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (A : Type) [CommRing A] [Algebra ℚ A] :
    Nonempty (D.hodgeCover.coverDerived.toAffineGroup.Points A ≃*
      D.targetDerived.toAffineGroup.Points A) :=
  ⟨D.coverDerivedPointsEquiv A⟩

theorem corrected_transfer_preserves_hyperspecial_level_membership
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    {g : D.targetGroup.Points (RationalPadicField p hp)}
    (hg : g ∈ D.targetPAdicLevel.subgroup) :
    AffineGroupHopf.Hom.pointsMap
        (A := RationalPadicField p hp) D.targetToBase g ∈
      D.hodgeCover.adjointPAdicLevel.subgroup :=
  D.pointsMap_mem_base_pAdicLevel hg

theorem corrected_transfer_surjective_etale_transition_is_proetale
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    {i j : D.baseTower.Level} (hij : i ≤ j)
    (hsurj : Surjective (D.baseTower.transition hij)) :
    ProEtale.IsVasiuProEtaleCover (D.baseTower.transition hij) :=
  D.tower_transition_proEtale hij hsurj

theorem corrected_transfer_composed_finite_level_transitions_are_etale
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    {i j k : D.baseTower.Level} (hij : i ≤ j) (hjk : j ≤ k) :
    Etale (D.baseTower.transition hjk ≫ D.baseTower.transition hij) :=
  D.baseTower.transition_comp_etale hij hjk

theorem corrected_transfer_consumes_external_theorem_on_actual_data
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (Tr : Va3Lemma623TransferTheorem D) :
    (S.reflexField D.hodgeCover.coverDatum).field ≤
        (S.reflexField D.targetDatum).field ∧
      ∃ (M₂ : IntegralModelScheme D.targetPrime.localRing)
        (U : Scheme.{0}) (i : U ⟶ D.baseModelOverTargetPrime.carrier)
        (n : M₂.carrier ⟶ U),
        IsOpenImmersion i ∧ IsClosedImmersion i ∧
          ProEtale.IsVasiuProEtaleCover n ∧
          IsIntegralHom (n ≫ i) ∧
          B.IsIntegralCanonicalModel D.targetGroup
            D.targetFiniteAdelicLevel D.targetDatum
            (S.reflexField D.targetDatum) D.targetPrime M₂ ∧
          Smooth M₂.structureMorphism := by
  obtain ⟨hreflex, M₂, U, i, n, g, hopen, hclosed, hpro, hnorm, hicm, hsmooth⟩ :=
    gst_8_2_4_preabelian_transfer D Tr
  exact ⟨hreflex, ⟨M₂, U, i, n, hopen, hclosed, hpro,
    hnorm.isIntegralHom, hicm, hsmooth⟩⟩

end VasiuICM

#print axioms VasiuICM.corrected_transfer_galois_base_is_actual_finite_etale_quotient
#print axioms VasiuICM.corrected_transfer_galois_source_model_ep_is_derived
#print axioms
  VasiuICM.corrected_transfer_galois_generic_semilinear_map_extends_uniquely
#print axioms VasiuICM.corrected_transfer_galois_source_component_has_actual_descent_datum
#print axioms VasiuICM.corrected_transfer_mumford_boundary_only_descends_actual_component
#print axioms
  VasiuICM.corrected_transfer_generic_component_comparison_is_induced_by_finite_map
#print axioms
  VasiuICM.corrected_transfer_generic_component_action_is_constructed
#print axioms
  VasiuICM.corrected_transfer_source_integral_component_action_extends_by_ep
#print axioms
  VasiuICM.corrected_transfer_ep_extension_preserves_source_component
#print axioms
  VasiuICM.corrected_transfer_integral_component_galois_action_is_constructed
#print axioms
  VasiuICM.corrected_transfer_component_action_has_affine_orbits
#print axioms
  VasiuICM.corrected_transfer_mumford_effectivity_applies_to_constructed_datum
#print axioms
  VasiuICM.corrected_transfer_effective_component_maps_to_target_ambient
#print axioms
  VasiuICM.corrected_transfer_descended_generic_component_matches_after_galois_extension
#print axioms
  VasiuICM.corrected_transfer_descended_generic_component_matches_over_target_field
#print axioms
  VasiuICM.corrected_transfer_descended_generic_component_is_generic_ambient_map
