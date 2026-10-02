import RequestProject.Conditional.Va3SourceIntegralComponentCore
import RequestProject.Conditional.HealthyCoverGenericActionExtension
import RequestProject.Foundations.FlatFpqcDescent
import RequestProject.Foundations.AffineFlatDescent
import RequestProject.Conditional.FiniteTransitionCoverNormalization
import RequestProject.Foundations.RelativeNormalizationDescent

/-!
Va3 Lemma 6.2.3: the Galois component descent datum, its effective descent and the descended maps (split out of `CorrectedPreabelianTransferSourceData`).
-/

namespace VasiuICM

universe u v w

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

attribute [local instance] genericInclusion_quasiCompact
  genericInclusion_quasiSeparated

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}


/-- **The narrow cited/source component theorem used at Va3 line 4712.**

Va3 Remarks 3.2.14--3.2.15 reduce this to the closed-embedding theorem
modeled on [De1, 1.15], together with geometric connectedness supplied by the
existing auxiliary integral canonical model.  The proof of Va3 6.2.3 then
chooses the open-and-closed source component `C'_p` and its Galois-base
extension `C''_p` from the source ICM (line 4712; cf. Va3 3.2.3(1)--(2)).

Pinned Mathlib does not construct canonical Shimura varieties, and the
project's concrete ICM predicate deliberately omits their prime-to-`p`
component action.  This theorem is therefore retained as an
actual-object-indexed canonical-Shimura-component boundary.  Its output stops
at the actual generic components, the actual integral source component, and
their commuting generic-fibre identifications.  It contains no Galois action,
effective descent, descended open component, pro-etale factorization, EP
transfer, or target ICM conclusion. -/
structure Va3Remarks3214And3215ComponentTheorem
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  compare : ∀ E : Va3FiniteGaloisBase D.targetPrime.localRing,
    Va3GenericComponentComparison D E
  /-- Vasiu's actual `C''_p`, selected from the existing source ICM and
  identified with the generic component returned above. -/
  integralComponent : ∀ E : Va3FiniteGaloisBase D.targetPrime.localRing,
    Va3SourceIntegralComponent D E (compare E)
  /-- The selected generic component action is the restriction of the
  canonical Galois action on the actual scalar-extended source model.  This
  is the commuting generic-fibre relation supplied by the same canonical
  Shimura-component comparison, not an affine-orbit or descent conclusion. -/
  baseChangeCompatibility :
    ∀ E : Va3FiniteGaloisBase D.targetPrime.localRing,
      (integralComponent E).BaseChangeCompatibility

/-- **The actual Galois descent datum on a selected source component.**

The component is a genuine represented connected component of the source
model over the finite Galois base.  Its action is an actual group homomorphism
into scheme automorphisms over the target reflex base; hence its multiplication
law is the Galois cocycle.  `semilinear` says that this action covers the
displayed action on the Galois base.  The final field is precisely Mumford's
affine-orbit hypothesis, stated on actual points and actual affine opens. -/
structure Va3GaloisComponentDescentDatum
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) where
  /-- The selected actual connected component over the Galois base. -/
  sourceComponent : SchemeConnectedComponent E.sourceModel.carrier
  /-- The actual Galois action on the component over the target reflex base.
  As a group homomorphism, this includes the identity and cocycle laws. -/
  action : FiniteLevel.HeckeAction E.group
    ((sourceComponent.inclusion ≫ E.sourceModel.structureMorphism) ≫ E.base.baseMap)
  /-- The component action is semilinear over the Galois action on the
  extension base. -/
  semilinear : ∀ σ : E.group,
    (action σ).toHom ≫ sourceComponent.inclusion ≫
        E.sourceModel.structureMorphism =
      sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
        (E.action σ).toHom
  /-- Mumford's exact quotient-existence hypothesis: every finite orbit is
  contained in an affine open subscheme. -/
  orbit_hasAffineOpen : ∀ x : sourceComponent.carrier,
    ∃ U : sourceComponent.carrier.Opens, IsAffineOpen U ∧
      ∀ σ : E.group, (action σ).toHom.base x ∈ U
  /-- The component is smooth of finite type (see `Va3SourceIntegralComponent.sourceComponent_smooth`). -/
  sourceComponent_smooth : Smooth (E.sourceComponentStructure sourceComponent)

namespace Va3SourceIntegralComponent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- The constructed action, its proved semilinearity, and the proved affine
orbit theorem assemble the actual datum consumed by Mumford's effectivity
theorem. -/
noncomputable def galoisComponentDescentDatum
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility) :
    Va3GaloisComponentDescentDatum D E where
  sourceComponent := I.sourceComponent
  action := I.componentAction A
  semilinear := I.componentAction_semilinear A
  orbit_hasAffineOpen := I.componentAction_orbit_hasAffineOpen A K
  sourceComponent_smooth := I.sourceComponent_smooth

end Va3SourceIntegralComponent

/-- **The effective output of the actual Galois component descent datum.**

The descended object is only an actual scheme over the target reflex base,
together with the actual quotient projection and the actual comparison after
base change back to the finite Galois cover.  The two comparison equations
make the isomorphism compatible both with the quotient projection and with
the extension-base structure map. -/
structure Va3EffectiveGaloisComponentDescent
    {B : ModelGeometryBoundary.{v} S}
    {D : CorrectedPreabelianTransferData p hp S Lb B}
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    (A : Va3GaloisComponentDescentDatum D E) where
  /-- The descended component scheme over the target reflex base. -/
  descendedComponent : IntegralModelScheme D.targetPrime.localRing
  /-- The actual quotient/descent projection. -/
  projection : A.sourceComponent.carrier ⟶ descendedComponent.carrier
  /-- The projection lies over the target reflex base. -/
  projection_over : projection ≫ descendedComponent.structureMorphism =
    A.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
      E.base.baseMap
  /-- The descended component has the actual categorical quotient universal
  property for the displayed Galois action. -/
  projection_isQuotient :
    FiniteLevel.IsFiniteLevelQuotient A.action ⊤ projection
  /-- Pulling the descended scheme back to the Galois base recovers the
  selected source component. -/
  baseChangeIso :
    ICMBaseChange.baseChangeModel E.base descendedComponent.structureMorphism ≅
      A.sourceComponent.carrier
  /-- The base-change comparison recovers the quotient projection. -/
  baseChangeIso_projection : baseChangeIso.hom ≫ projection =
    ICMBaseChange.baseChangeProj E.base descendedComponent.structureMorphism
  /-- The base-change comparison is over the finite Galois extension base. -/
  baseChangeIso_commutes : baseChangeIso.hom ≫ A.sourceComponent.inclusion ≫
      E.sourceModel.structureMorphism =
    ICMBaseChange.baseChangeStruct E.base descendedComponent.structureMorphism

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}

/-- **The legacy smooth-component hypothesis descends to the target reflex
ring.** This finite-presentation consequence is retained for the remaining
finite-type consumers. It is stronger than the regular formal smoothness of
the all-level `C_p` in Va3, Lemma 6.2.3. -/
theorem descendedComponent_smooth (A : Va3GaloisComponentDescentDatum D E)
    (Q : Va3EffectiveGaloisComponentDescent A) :
    Smooth Q.descendedComponent.structureMorphism := by
  apply FlatBaseChange.smooth_of_pullback_snd_of_fppf
    Q.descendedComponent.structureMorphism E.base.baseMap
  change Smooth (ICMBaseChange.baseChangeStruct E.base
    Q.descendedComponent.structureMorphism)
  rw [← Q.baseChangeIso_commutes]
  letI : Smooth (E.sourceComponentStructure A.sourceComponent) :=
    A.sourceComponent_smooth
  infer_instance

/-- **The Mumford-descended component is flat without component smoothness.**

Upstairs it is an open-and-closed piece of the flat all-level source model.
Flatness descends along the finite etale Galois cover. In particular, this
argument does not use `sourceComponent_smooth` or impose finite presentation
on the all-level component. -/
theorem descendedComponent_flat (A : Va3GaloisComponentDescentDatum D E)
    (Q : Va3EffectiveGaloisComponentDescent A) :
    Flat Q.descendedComponent.structureMorphism := by
  apply MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Flat) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (f := Q.descendedComponent.structureMorphism) (g := E.base.baseMap)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  change Flat (ICMBaseChange.baseChangeStruct E.base
    Q.descendedComponent.structureMorphism)
  rw [← Q.baseChangeIso_commutes]
  haveI := E.sourceModel_flat
  infer_instance

end Va3EffectiveGaloisComponentDescent

/-- **The deliberately external effectivity theorem used at Va3 line 4712.**

This is the exact actual-object-indexed boundary for `[Mu1, p. 112]` (Mumford,
*Abelian Varieties*, Chapter III, Section 12, Theorem 1), together with the
standard Galois-descent identification after pullback.  Its input is the
actual finite Galois cover, actual faithful base action and quotient, actual
component action/cocycle, semilinearity equation, and Mumford affine-orbit
hypothesis.  Its output is only the descended component and its actual
base-change comparison. -/
structure Va3MumfordGaloisEffectivityTheorem
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  effectivity : ∀ (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : Va3GaloisComponentDescentDatum D E),
    Va3EffectiveGaloisComponentDescent A

namespace Va3SourceIntegralComponent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- Applying Mumford's cited theorem to the datum constructed above produces
the actual descended component.  The only external step in this definition is
the already isolated `[Mu1, Ch. III, §12, Thm. 1]` effectivity theorem. -/
noncomputable def effectiveGaloisComponentDescent
    (T : Va3MumfordGaloisEffectivityTheorem D)
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility) :
    Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K) :=
  T.effectivity E (I.galoisComponentDescentDatum A K)

/-- **The Mumford-descended component has the target extension property.**

The source component EP is transported across the effective descent
isomorphism, giving EP after pullback to the finite Galois extension.  The
general fpqc EP-descent theorem then descends it to the target reflex ring.
This formalizes the etale-local EP argument at the end of Va3, Lemma 6.2.3. -/
theorem descendedComponent_extensionProperty
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    ICMGeometry.HasExtensionProperty
      D.targetGenericShimuraVariety.testClass
      Q.descendedComponent.structureMorphism := by
  have hsymm : Q.baseChangeIso.inv ≫
        ICMBaseChange.baseChangeStruct E.base
          Q.descendedComponent.structureMorphism =
      E.sourceComponentStructure I.sourceComponent := by
    rw [← Q.baseChangeIso_commutes]
    simp
    rfl
  have hbase : ICMGeometry.HasExtensionProperty A.testClass
      (ICMBaseChange.baseChangeStruct E.base
        Q.descendedComponent.structureMorphism) :=
    ICMGeometry.hasExtensionProperty_of_iso Q.baseChangeIso.symm hsymm
      (I.sourceComponent_extensionProperty A)
  exact ICMBaseChange.hasExtensionProperty_descent E.base A.targetCartesian
    A.targetHealthyBaseChange (by infer_instance) (by infer_instance) hbase

end Va3SourceIntegralComponent

/-! ### The descended component maps to the actual target ambient model

After the effective quotient is constructed, Va3's component `C_p` is not
merely a scheme over the target reflex ring: it maps to the integral model in
which the target Shimura component is normalized.  This map is forced by the
source construction.  Over the Galois extension, the selected source
component maps through `M₁ -> M` and the target-reflex base coordinate to the
actual pullback `M_{O_(v₂)}`.  The constructed Galois action fixes both
coordinates, so the map descends through the categorical quotient.

Thus no ambient morphism or normalization conclusion is added to Mumford's
effectivity boundary below.  The ambient morphism and its base equation are
deduced from the already constructed action and quotient universal property. -/

namespace Va3SourceIntegralComponent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- The ambient map over the Galois extension is invariant under the actual
integral component action.  This is proved coordinatewise: the first
coordinate is fixed by EP uniqueness, and the second by semilinearity plus
the fact that the Galois base action lies over the target reflex base. -/
theorem toTargetAmbientOverExtension_invariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility) (sigma : E.group) :
    (I.componentAction A sigma).toHom ≫ I.toTargetAmbientOverExtension =
      I.toTargetAmbientOverExtension := by
  apply Limits.pullback.hom_ext
  · change (I.componentAction A sigma).toHom ≫
        I.toTargetAmbientOverExtension ≫
          Limits.pullback.fst D.baseModel.structureMorphism
            D.arithmeticBaseMap.baseMap =
      I.toTargetAmbientOverExtension ≫
        Limits.pullback.fst D.baseModel.structureMorphism
          D.arithmeticBaseMap.baseMap
    rw [I.toTargetAmbientOverExtension_fst, ← Category.assoc,
      I.componentAction_sourceProjection A K sigma]
  · change (I.componentAction A sigma).toHom ≫
        I.toTargetAmbientOverExtension ≫
          D.baseModelOverTargetPrime.structureMorphism =
      I.toTargetAmbientOverExtension ≫
        D.baseModelOverTargetPrime.structureMorphism
    rw [I.toTargetAmbientOverExtension_struct]
    have h := congrArg
      (fun q : I.sourceComponent.carrier ⟶
          ICMGeometry.baseScheme E.extensionRing => q ≫ E.base.baseMap)
      (I.componentAction_semilinear A sigma)
    simpa only [Category.assoc, FiniteLevel.AutOver.toHom_over] using h

end Va3SourceIntegralComponent

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- **The actual descended morphism `C_p -> M_{O_(v₂)}`.**

It is constructed from the categorical quotient universal property after
the preceding theorem proves invariance.  In particular it is not a field of
the Mumford effectivity theorem. -/
noncomputable def descendedToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.descendedComponent.carrier ⟶ D.baseModelOverTargetPrime.carrier :=
  Q.projection_isQuotient.desc I.toTargetAmbientOverExtension (by
    intro sigma _
    exact I.toTargetAmbientOverExtension_invariant A K sigma)

/-- Pulling the descended ambient morphism back along the quotient projection
recovers the concrete source-component morphism from which it was built. -/
@[reassoc (attr := simp)]
theorem projection_descendedToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.projection ≫ Q.descendedToAmbient I A K =
      I.toTargetAmbientOverExtension :=
  Q.projection_isQuotient.proj_desc _ _

/-- The descended ambient morphism is genuinely a morphism over the target
reflex-prime base.  The equation is proved after the quotient projection,
using its categorical epimorphism property. -/
theorem descendedToAmbient_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.descendedToAmbient I A K ≫
        D.baseModelOverTargetPrime.structureMorphism =
      Q.descendedComponent.structureMorphism := by
  apply Q.projection_isQuotient.hom_ext
  rw [← Category.assoc, Q.projection_descendedToAmbient,
    I.toTargetAmbientOverExtension_struct, Q.projection_over]
  rfl

/-- The quotient property also gives uniqueness of the descended ambient
map from its pullback to the selected Galois component. -/
theorem descendedToAmbient_unique
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (f : Q.descendedComponent.carrier ⟶ D.baseModelOverTargetPrime.carrier)
    (hf : Q.projection ≫ f = I.toTargetAmbientOverExtension) :
    f = Q.descendedToAmbient I A K := by
  apply Q.projection_isQuotient.hom_ext
  rw [hf, Q.projection_descendedToAmbient]

/-- The effective quotient projection is the actual pullback of the finite
Galois arithmetic cover.  This is implicit in the carried base-change
isomorphism and is now recorded as the cartesian square used by descent. -/
theorem projection_isPullback
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsPullback Q.projection
      (E.sourceComponentStructure I.sourceComponent)
      Q.descendedComponent.structureMorphism E.base.baseMap := by
  apply (IsPullback.of_hasPullback Q.descendedComponent.structureMorphism
    E.base.baseMap).of_iso' Q.baseChangeIso.symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _)
  · have h := congrArg (fun z => Q.baseChangeIso.inv ≫ z)
      Q.baseChangeIso_projection
    simpa [Category.assoc, ICMBaseChange.baseChangeProj] using h.symm
  · have h := congrArg (fun z => Q.baseChangeIso.inv ≫ z)
      Q.baseChangeIso_commutes
    simpa [Category.assoc, ICMBaseChange.baseChangeStruct] using h.symm
  · simp
  · simp

/-- The quotient projection is finite, by cartesian descent from the finite
Galois arithmetic map. -/
theorem projection_isFinite
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsFinite Q.projection := by
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (Q.projection_isPullback I A K).flip
      (inferInstance : IsFinite E.base.baseMap)

/-- The quotient projection is etale, by the same cartesian square. -/
theorem projection_etale
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Etale Q.projection := by
  exact MorphismProperty.of_isPullback (P := @Etale)
    (Q.projection_isPullback I A K).flip
      (inferInstance : Etale E.base.baseMap)

/-- The quotient projection is surjective, so it is the finite etale fpqc
cover along which the normalization comparison is checked. -/
theorem projection_surjective
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Surjective Q.projection := by
  exact MorphismProperty.of_isPullback (P := @Surjective)
    (Q.projection_isPullback I A K).flip
      (inferInstance : Surjective E.base.baseMap)

/-- The descended component has dense generic fibre without smoothness.
Density on the healthy source component descends through the surjective
Galois quotient; cartesianness of the arithmetic generic square supplies
the factorization through the target generic fibre. -/
theorem descendedComponent_genericFibre_dense
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    DenseRange (ICMGeometry.genericFibreProj
      Q.descendedComponent.structureMorphism).base := by
  let s := E.sourceComponentStructure I.sourceComponent
  have hdense : DenseRange (ICMGeometry.genericFibreProj s).base :=
    A.genericFibre_dense s (E.sourceComponent_healthy A I.sourceComponent)
  have hp : Function.Surjective Q.projection.base :=
    (Q.projection_surjective I A K).1
  have hdenseComp : DenseRange
      (Q.projection.base ∘ (ICMGeometry.genericFibreProj s).base) :=
    hp.denseRange.comp hdense Q.projection.continuous
  have hprojection : Q.projection ≫ Q.descendedComponent.structureMorphism =
      s ≫ E.base.baseMap := by
    simpa only [s, Va3FiniteGaloisBase.sourceComponentStructure, Category.assoc] using
      Q.projection_over
  let k := (ICMBaseChange.genericFibreOverBase E.base A.targetCartesian s).hom ≫
    ICMGeometry.genericFibreMap Q.projection hprojection
  have hk : k ≫ ICMGeometry.genericFibreProj
        Q.descendedComponent.structureMorphism =
      ICMGeometry.genericFibreProj s ≫ Q.projection := by
    simp [k, s]
  have hdenseComp' : DenseRange
      (ICMGeometry.genericFibreProj s ≫ Q.projection).base := by
    simpa only [Scheme.Hom.comp_base] using hdenseComp
  rw [← hk] at hdenseComp'
  exact DenseRange.of_comp (by
    simpa only [Scheme.Hom.comp_base] using hdenseComp')

/-- The actual base change of the descended ambient map is the integral map
constructed upstairs on the selected Galois component, transported across the
effective descent isomorphism. -/
theorem baseChangeMap_descendedToAmbient_eq
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    ICMBaseChange.baseChangeMap E.base (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K) =
      Q.baseChangeIso.hom ≫ I.toTargetAmbientBaseChange := by
  apply ICMBaseChange.baseChange_hom_ext
  · rw [ICMBaseChange.baseChangeMap_proj, Category.assoc,
      I.toTargetAmbientBaseChange_proj]
    rw [← Q.projection_descendedToAmbient I A K,
      ← Category.assoc, Q.baseChangeIso_projection]
  · rw [ICMBaseChange.baseChangeMap_struct, Category.assoc,
      I.toTargetAmbientBaseChange_struct]
    exact Q.baseChangeIso_commutes.symm

/-- The scalar extension of `descendedToAmbient` is integral. -/
theorem baseChangeMap_descendedToAmbient_integral
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsIntegralHom
      (ICMBaseChange.baseChangeMap E.base (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K)) := by
  rw [Q.baseChangeMap_descendedToAmbient_eq I A K]
  letI : IsIntegralHom I.toTargetAmbientBaseChange :=
    I.toTargetAmbientBaseChange_integral
  infer_instance

/-- The descended component map is universally closed.  This is the half of
integrality which already has fpqc descent support in pinned Mathlib: after
the finite etale target-base cover its actual base change is integral, hence
universally closed. -/
theorem descendedToAmbient_universallyClosed
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    UniversallyClosed (Q.descendedToAmbient I A K) := by
  have hpb := ICMBaseChange.isPullback_baseChangeMap E.base
    (Q.descendedToAmbient I A K) (Q.descendedToAmbient_over I A K)
  have hcover :
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
        (ICMBaseChange.baseChangeProj E.base
          D.baseModelOverTargetPrime.structureMorphism) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Surjective
        (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
          E.base.baseMap)
      infer_instance
    · change Flat
        (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
          E.base.baseMap)
      infer_instance
    · change QuasiCompact
        (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
          E.base.baseMap)
      infer_instance
  apply MorphismProperty.of_isPullback_of_descendsAlong
    (P := @UniversallyClosed)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip hcover
  letI : IsIntegralHom
      (ICMBaseChange.baseChangeMap E.base (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K)) :=
    Q.baseChangeMap_descendedToAmbient_integral I A K
  infer_instance

/-- Legacy finite-type consequence using the component-smoothness field. Its composite
with the ambient structure morphism is the smooth structure morphism of the
descended component, and local finite type is right cancellative. -/
theorem descendedToAmbient_locallyOfFiniteType
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    LocallyOfFiniteType (Q.descendedToAmbient I A K) := by
  letI : Smooth Q.descendedComponent.structureMorphism :=
    Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K)
  haveI : LocallyOfFiniteType
      (Q.descendedToAmbient I A K ≫
        D.baseModelOverTargetPrime.structureMorphism) := by
    rw [Q.descendedToAmbient_over I A K]
    infer_instance
  exact locallyOfFiniteType_of_comp (Q.descendedToAmbient I A K)
    D.baseModelOverTargetPrime.structureMorphism

/-- The descended component map is separated.  After the finite etale base
change it is integral, so its diagonal is universally closed.  Universally
closed morphisms descend fpqc, as do their diagonals; the diagonal downstairs
is always an immersion and a universally closed immersion is closed. -/
theorem descendedToAmbient_separated
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsSeparated (Q.descendedToAmbient I A K) := by
  let g := Q.descendedToAmbient I A K
  let g' := ICMBaseChange.baseChangeMap E.base g
    (Q.descendedToAmbient_over I A K)
  let pN := ICMBaseChange.baseChangeProj E.base
    D.baseModelOverTargetPrime.structureMorphism
  have hpb := ICMBaseChange.isPullback_baseChangeMap E.base g
    (Q.descendedToAmbient_over I A K)
  have hcover :
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) pN := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Surjective (Limits.pullback.fst
        D.baseModelOverTargetPrime.structureMorphism E.base.baseMap)
      infer_instance
    · change Flat (Limits.pullback.fst
        D.baseModelOverTargetPrime.structureMorphism E.base.baseMap)
      infer_instance
    · change QuasiCompact (Limits.pullback.fst
        D.baseModelOverTargetPrime.structureMorphism E.base.baseMap)
      infer_instance
  haveI : IsIntegralHom g' := by
    dsimp [g']
    exact Q.baseChangeMap_descendedToAmbient_integral I A K
  have hdiag : (MorphismProperty.diagonal @UniversallyClosed) g := by
    apply MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.diagonal @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip hcover
    change UniversallyClosed (Limits.pullback.diagonal g')
    infer_instance
  letI : UniversallyClosed (Limits.pullback.diagonal g) := hdiag
  exact ⟨IsClosedImmersion.of_isPreimmersion (Limits.pullback.diagonal g)
    (Limits.pullback.diagonal g).isClosedMap.isClosed_range⟩

/-- Legacy quasi-finiteness consequence using the component-smoothness field. Its scalar
extension is finite because it is both integral and locally of finite type.
For a point downstairs, choose a point above it in the finite etale target
cover.  The cartesian square then maps the finite upstairs fibre onto the
downstairs fibre, proving that every downstairs fibre is finite. -/
theorem descendedToAmbient_locallyQuasiFinite
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    LocallyQuasiFinite (Q.descendedToAmbient I A K) := by
  let g := Q.descendedToAmbient I A K
  let g' := ICMBaseChange.baseChangeMap E.base g
    (Q.descendedToAmbient_over I A K)
  let pM := ICMBaseChange.baseChangeProj E.base
    Q.descendedComponent.structureMorphism
  let pN := ICMBaseChange.baseChangeProj E.base
    D.baseModelOverTargetPrime.structureMorphism
  have hpb := ICMBaseChange.isPullback_baseChangeMap E.base g
    (Q.descendedToAmbient_over I A K)
  letI : LocallyOfFiniteType g := Q.descendedToAmbient_locallyOfFiniteType I A K
  letI : IsIntegralHom g' := by
    dsimp [g']
    exact Q.baseChangeMap_descendedToAmbient_integral I A K
  haveI : LocallyOfFiniteType g' := by
    exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      hpb (inferInstance : LocallyOfFiniteType g)
  letI : IsFinite g' :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g').mpr
      ⟨inferInstance, inferInstance⟩
  apply LocallyQuasiFinite.of_finite_preimage_singleton g
  intro x
  have hpN : Surjective pN := by
    change Surjective (Limits.pullback.fst
      D.baseModelOverTargetPrime.structureMorphism E.base.baseMap)
    infer_instance
  obtain ⟨x', hx'⟩ := hpN.surj x
  have hfinite : (g' ⁻¹' {x'}).Finite := g'.finite_preimage_singleton x'
  refine (hfinite.image pM.base).subset ?_
  intro y hy
  have hgy : g.base y = x := hy
  have heq : pN.base x' = g.base y := by rw [hx', hgy]
  obtain ⟨z, hzfst, hzsnd⟩ :=
    Scheme.Pullback.exists_preimage_pullback x' y heq
  let y' := hpb.flip.isoPullback.inv.base z
  have hy'g : g'.base y' = x' := by
    change (hpb.flip.isoPullback.inv ≫ g').base z = x'
    rw [hpb.flip.isoPullback_inv_fst]
    exact hzfst
  have hy'p : pM.base y' = y := by
    change (hpb.flip.isoPullback.inv ≫ pM).base z = y
    rw [hpb.flip.isoPullback_inv_snd]
    exact hzsnd
  exact ⟨y', hy'g, hy'p⟩

/-- Legacy finiteness consequence using the component-smoothness field. It is proper by separatedness,
universal closedness and local finite type, and it is locally quasi-finite by
the finite-fibre argument above. -/
theorem descendedToAmbient_isFinite
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsFinite (Q.descendedToAmbient I A K) := by
  let g := Q.descendedToAmbient I A K
  letI : LocallyOfFiniteType g := Q.descendedToAmbient_locallyOfFiniteType I A K
  letI : IsSeparated g := Q.descendedToAmbient_separated I A K
  letI : UniversallyClosed g := Q.descendedToAmbient_universallyClosed I A K
  letI : IsProper g := ⟨⟩
  letI : LocallyQuasiFinite g := Q.descendedToAmbient_locallyQuasiFinite I A K
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

/-- **The Mumford-descended component maps integrally to the target ambient
model.**  This is the normalization universal property's missing hypothesis;
it now follows directly by fpqc descent from the actual integral base change.
No component smoothness, local finite type, quasi-finiteness, or finiteness
argument enters this proof. The legacy smoothness field remains in the source
records for other consumers. -/
theorem descendedToAmbient_integral
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsIntegralHom (Q.descendedToAmbient I A K) := by
  have hpb := ICMBaseChange.isPullback_baseChangeMap E.base
    (Q.descendedToAmbient I A K) (Q.descendedToAmbient_over I A K)
  have hcover :
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
        (ICMBaseChange.baseChangeProj E.base
          D.baseModelOverTargetPrime.structureMorphism) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Surjective
        (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
          E.base.baseMap)
      infer_instance
    · change Flat
        (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
          E.base.baseMap)
      infer_instance
    · change QuasiCompact
        (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
          E.base.baseMap)
      infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsIntegralHom)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip hcover
    (Q.baseChangeMap_descendedToAmbient_integral I A K)

/-! ### The descended generic component after the Galois extension

The effective quotient first identifies the descended component only after
pullback to the finite Galois arithmetic base.  Taking generic fibres and
using the already constructed Shimura-component comparisons therefore gives
an actual isomorphism after extension to the Galois fraction field.  This is
the dependency immediately preceding descent of that isomorphism to the
target reflex field in Va3, Lemma 6.2.3.

Nothing in this construction assumes that the descended component is a
normalization or an open component of the target model. -/

/-- Pulling the generic fibre of the Mumford-descended component to the
Galois fraction field recovers the generic fibre of the selected integral
source component.  The comparison is constructed from the actual
base-change isomorphism in the effective descent output. -/
noncomputable def descendedGenericOverExtensionIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Limits.pullback
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap ≅
      ICMGeometry.genericFibre
        (E.sourceComponentStructure I.sourceComponent) :=
  (ICMBaseChange.genericFibreBaseChangeIso E.base
      Q.descendedComponent.structureMorphism).symm ≪≫
    ICMGeometry.genericFibreMapIso Q.baseChangeIso
      Q.baseChangeIso_commutes

/-- The preceding generic comparison is an isomorphism over the actual
Galois fraction field. -/
theorem descendedGenericOverExtensionIso_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericOverExtensionIso I A K).hom ≫
        ICMGeometry.genericFibreStruct
          (E.sourceComponentStructure I.sourceComponent) =
      Limits.pullback.snd
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap := by
  rw [descendedGenericOverExtensionIso, Iso.trans_hom]
  rw [ICMGeometry.genericFibreMapIso_hom, Category.assoc,
    ICMGeometry.genericFibreMap_struct]
  rw [← ICMBaseChange.genericFibreBaseChangeIso_hom_snd E.base
    Q.descendedComponent.structureMorphism]
  simp only [Iso.symm_hom, Iso.inv_hom_id_assoc]

/-- The component isomorphism induced by the finite Shimura map is an
isomorphism over the Galois fraction field also in the reverse direction. -/
theorem genericComponentComparison_inv_over
    :
    C.comparison.iso.inv ≫ C.targetComponent.inclusion ≫
        E.targetGenericOverExtensionStruct =
      C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct := by
  have h : C.comparison.iso.hom ≫
        (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct) =
      C.targetComponent.inclusion ≫
        E.targetGenericOverExtensionStruct := by
    rw [← Category.assoc, C.comparison.commutes, Category.assoc,
      E.genericComparisonOverExtension_commutes]
  rw [← h]
  simp

/-- The selected target component over the Galois field is the actual scalar
extension of the component selected over the target reflex field, including
in the inverse direction used by the descended generic comparison. -/
theorem targetComponentBaseChangeIso_inv_over
    :
    C.targetComponentBaseChangeIso.inv ≫
        Limits.pullback.snd
          (C.targetComponentOverBase.inclusion ≫
            D.targetGenericShimuraVariety.structureMorphism)
          E.base.genericMap =
      C.targetComponent.inclusion ≫
        E.targetGenericOverExtensionStruct := by
  rw [← E.targetComponentOverExtensionMap_snd
    C.targetComponentOverBase]
  rw [← Category.assoc, ← C.targetComponentBaseChangeIso_commutes]
  simp

/-- **The actual generic component comparison after Galois extension.**

After extending the generic fibre of the Mumford-descended component to the
finite Galois field, it is identified successively with the generic fibre of
`C''_p`, the auxiliary Shimura component, the target Shimura component, and
finally the scalar extension of Vasiu's selected component `C`.  Every arrow
in this composite was constructed before effective descent; no target-model
or normalization conclusion is assumed. -/
noncomputable def descendedTargetGenericComparisonOverExtension
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Limits.pullback
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap ≅
      E.targetComponentOverExtension C.targetComponentOverBase :=
  Q.descendedGenericOverExtensionIso I A K ≪≫
    I.genericIso ≪≫ C.comparison.iso.symm ≪≫
      C.targetComponentBaseChangeIso.symm

/-- The constructed comparison of generic components is genuinely over the
finite Galois fraction field. -/
theorem descendedTargetGenericComparisonOverExtension_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
        Limits.pullback.snd
          (C.targetComponentOverBase.inclusion ≫
            D.targetGenericShimuraVariety.structureMorphism)
          E.base.genericMap =
      Limits.pullback.snd
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap := by
  change (Q.descendedGenericOverExtensionIso I A K).hom ≫
      I.genericIso.hom ≫ C.comparison.iso.inv ≫
      C.targetComponentBaseChangeIso.inv ≫ _ = _
  rw [targetComponentBaseChangeIso_inv_over]
  rw [← Category.assoc, genericComponentComparison_inv_over]
  simp only [Category.assoc]
  rw [I.genericIso_over]
  exact Q.descendedGenericOverExtensionIso_over I A K

/-! ### Effective descent of the generic connected-component comparison

The comparison just constructed over the finite Galois fraction field is
equivariant for the two canonical scalar-extension actions.  Va3's actual
generic Galois torsor then makes the two projections categorical quotients.
Descending the comparison and its inverse separately, and checking their
identities after those epimorphic projections, constructs the required
isomorphism over the target reflex field.  No normalization or target-model
conclusion enters this descent. -/

theorem component_hom_ext
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    {Z : Scheme.{0}} {f g : Z ⟶ I.sourceComponent.carrier}
    (hproj : f ≫ Q.projection = g ≫ Q.projection)
    (hstruct : f ≫ I.sourceComponent.inclusion ≫
        E.sourceModel.structureMorphism =
      g ≫ I.sourceComponent.inclusion ≫
        E.sourceModel.structureMorphism) : f = g := by
  apply (cancel_mono Q.baseChangeIso.inv).mp
  apply Limits.pullback.hom_ext
  · have hinv : Q.baseChangeIso.inv ≫
        Limits.pullback.fst Q.descendedComponent.structureMorphism
          E.base.baseMap = Q.projection := by
      have h := Q.baseChangeIso_projection
      change Q.baseChangeIso.hom ≫ Q.projection =
        Limits.pullback.fst Q.descendedComponent.structureMorphism
          E.base.baseMap at h
      rw [← h]
      simp
    rw [Category.assoc, hinv, Category.assoc, hinv]
    exact hproj
  · have hinv : Q.baseChangeIso.inv ≫
        Limits.pullback.snd Q.descendedComponent.structureMorphism
          E.base.baseMap =
        I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism := by
      have h := Q.baseChangeIso_commutes
      change Q.baseChangeIso.hom ≫ I.sourceComponent.inclusion ≫
          E.sourceModel.structureMorphism =
        Limits.pullback.snd Q.descendedComponent.structureMorphism
          E.base.baseMap at h
      rw [← h]
      simp
    rw [Category.assoc, hinv, Category.assoc, hinv]
    exact hstruct

theorem descendedGenericOverExtensionIso_proj_projection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericOverExtensionIso I A K).hom ≫
        ICMGeometry.genericFibreProj
          (E.sourceComponentStructure I.sourceComponent) ≫
        Q.projection =
      Limits.pullback.fst
          (ICMGeometry.genericFibreStruct
            Q.descendedComponent.structureMorphism)
          E.base.genericMap ≫
        ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism := by
  rw [descendedGenericOverExtensionIso, Iso.trans_hom,
    ICMGeometry.genericFibreMapIso_hom]
  have hmap := ICMGeometry.genericFibreMap_proj Q.baseChangeIso.hom
    Q.baseChangeIso_commutes
  change ICMGeometry.genericFibreMap Q.baseChangeIso.hom _ ≫
      ICMGeometry.genericFibreProj
        (E.sourceComponentStructure I.sourceComponent) =
    ICMGeometry.genericFibreProj
        (ICMBaseChange.baseChangeStruct E.base
          Q.descendedComponent.structureMorphism) ≫
      Q.baseChangeIso.hom at hmap
  have hmapQ := congrArg (fun z => z ≫ Q.projection) hmap
  simp only [Category.assoc] at hmapQ
  have hmapAll := congrArg (fun z =>
    (ICMBaseChange.genericFibreBaseChangeIso E.base
      Q.descendedComponent.structureMorphism).symm.hom ≫ z) hmapQ
  dsimp only at hmapAll
  simp only [Category.assoc]
  rw [hmapAll]
  have hp := Q.baseChangeIso_projection
  change Q.baseChangeIso.hom ≫ Q.projection =
    Limits.pullback.fst Q.descendedComponent.structureMorphism
      E.base.baseMap at hp
  rw [hp]
  have h := ICMBaseChange.genericFibreBaseChangeIso_hom_fst_proj E.base
    Q.descendedComponent.structureMorphism
  change (ICMBaseChange.genericFibreBaseChangeIso E.base
      Q.descendedComponent.structureMorphism).symm.hom ≫
      ICMBaseChange.bcToModel E.base
        Q.descendedComponent.structureMorphism = _
  rw [← h, ← Category.assoc]
  simp

theorem descendedGenericOverExtensionIso_equivariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) (sigma : E.group) :
    (E.genericBaseChangeAction
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma).toHom ≫
        (Q.descendedGenericOverExtensionIso I A K).hom =
      (Q.descendedGenericOverExtensionIso I A K).hom ≫
        (I.genericAction sigma).toHom := by
  apply ICMGeometry.genericFibre_hom_ext
  · apply Q.component_hom_ext I A K
    · have hinv := Q.projection_isQuotient.invariant sigma (by simp)
      change (I.componentAction A sigma).toHom ≫ Q.projection =
        Q.projection at hinv
      rw [I.componentAction_toHom] at hinv
      have hact := I.genericAction_proj A sigma
      have hactQ := congrArg (fun z => z ≫ Q.projection) hact
      simp only [Category.assoc] at hactQ
      have hactAll := congrArg (fun z =>
        (Q.descendedGenericOverExtensionIso I A K).hom ≫ z) hactQ
      dsimp only at hactAll
      simp only [Category.assoc]
      rw [Q.descendedGenericOverExtensionIso_proj_projection I A K]
      rw [hactAll]
      rw [hinv]
      simp
      exact (Q.descendedGenericOverExtensionIso_proj_projection I A K).symm
    · change
        ((E.genericBaseChangeAction
            (ICMGeometry.genericFibreStruct
              Q.descendedComponent.structureMorphism) sigma).toHom ≫
          (Q.descendedGenericOverExtensionIso I A K).hom) ≫
            ICMGeometry.genericFibreProj
              (E.sourceComponentStructure I.sourceComponent) ≫
            E.sourceComponentStructure I.sourceComponent =
        ((Q.descendedGenericOverExtensionIso I A K).hom ≫
          (I.genericAction sigma).toHom) ≫
            ICMGeometry.genericFibreProj
              (E.sourceComponentStructure I.sourceComponent) ≫
            E.sourceComponentStructure I.sourceComponent
      simp only [Category.assoc]
      rw [ICMGeometry.genericFibre_condition]
      have hover := Q.descendedGenericOverExtensionIso_over I A K
      have hoverI := congrArg (fun z =>
        z ≫ ICMGeometry.genericInclusion E.extensionRing) hover
      simp only [Category.assoc] at hoverI
      have hoverAll := congrArg (fun z =>
        (E.genericBaseChangeAction
          (ICMGeometry.genericFibreStruct
            Q.descendedComponent.structureMorphism) sigma).toHom ≫ z) hoverI
      dsimp only at hoverAll
      have hsem := I.genericAction_semilinear sigma
      have hsemI := congrArg (fun z =>
        z ≫ ICMGeometry.genericInclusion E.extensionRing) hsem
      simp only [Category.assoc] at hsemI
      have hsemAll := congrArg (fun z =>
        (Q.descendedGenericOverExtensionIso I A K).hom ≫ z) hsemI
      dsimp only at hsemAll
      have hoverAct := congrArg (fun z => z ≫
        (E.genericAction sigma).toHom ≫
          ICMGeometry.genericInclusion E.extensionRing) hover
      simp only [Category.assoc] at hoverAct
      rw [hoverAll, hsemAll, hoverAct]
      have hsnd := E.genericBaseChangeAction_toHom_snd
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma
      have hsndI := congrArg (fun z =>
        z ≫ ICMGeometry.genericInclusion E.extensionRing) hsnd
      simpa only [Category.assoc] using hsndI
  · have hover := Q.descendedGenericOverExtensionIso_over I A K
    have hoverAll := congrArg (fun z =>
      (E.genericBaseChangeAction
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma).toHom ≫ z) hover
    dsimp only at hoverAll
    have hsem := I.genericAction_semilinear sigma
    have hsemAll := congrArg (fun z =>
      (Q.descendedGenericOverExtensionIso I A K).hom ≫ z) hsem
    dsimp only at hsemAll
    have hoverAct := congrArg (fun z =>
      z ≫ (E.genericAction sigma).toHom) hover
    simp only [Category.assoc] at hoverAct
    simp only [Category.assoc]
    rw [hoverAll, hsemAll, hoverAct]
    exact E.genericBaseChangeAction_toHom_snd _ sigma

theorem descendedTargetGenericComparisonOverExtension_equivariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) (sigma : E.group) :
    (E.genericBaseChangeAction
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma).toHom ≫
        (Q.descendedTargetGenericComparisonOverExtension I A K).hom =
      (Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
        (E.genericBaseChangeAction
          (C.targetComponentOverBase.inclusion ≫
            D.targetGenericShimuraVariety.structureMorphism) sigma).toHom := by
  have h0 := Q.descendedGenericOverExtensionIso_equivariant I A K sigma
  have hI : (I.genericAction sigma).toHom ≫ I.genericIso.hom =
      I.genericIso.hom ≫ (C.coverAction sigma).toHom := by
    simp [Va3SourceIntegralComponent.genericAction,
      Va3GenericComponentComparison.transportAction_toHom]
    rfl
  have hC : (C.coverAction sigma).toHom ≫ C.comparison.iso.inv =
      C.comparison.iso.inv ≫ (C.targetAction sigma).toHom := by
    simp [Va3GenericComponentComparison.coverAction,
      Va3GenericComponentComparison.transportAction_toHom]
  have hT : (C.targetAction sigma).toHom ≫
        C.targetComponentBaseChangeIso.inv =
      C.targetComponentBaseChangeIso.inv ≫
        (E.genericBaseChangeAction
          (C.targetComponentOverBase.inclusion ≫
            D.targetGenericShimuraVariety.structureMorphism) sigma).toHom := by
    simp [Va3GenericComponentComparison.targetAction,
      Va3GenericComponentComparison.transportAction_toHom]
  have h0' := congrArg (fun z => z ≫ I.genericIso.hom ≫
    C.comparison.iso.inv ≫ C.targetComponentBaseChangeIso.inv) h0
  simp only [Category.assoc] at h0'
  have hI' := congrArg (fun z =>
    (Q.descendedGenericOverExtensionIso I A K).hom ≫ z ≫
      C.comparison.iso.inv ≫ C.targetComponentBaseChangeIso.inv) hI
  simp only [Category.assoc] at hI'
  have hC' := congrArg (fun z =>
    (Q.descendedGenericOverExtensionIso I A K).hom ≫ I.genericIso.hom ≫
      z ≫ C.targetComponentBaseChangeIso.inv) hC
  simp only [Category.assoc] at hC'
  have hT' := congrArg (fun z =>
    (Q.descendedGenericOverExtensionIso I A K).hom ≫ I.genericIso.hom ≫
      C.comparison.iso.inv ≫ z) hT
  dsimp only at hT'
  change _ ≫ (Q.descendedGenericOverExtensionIso I A K).hom ≫
      I.genericIso.hom ≫ C.comparison.iso.inv ≫
        C.targetComponentBaseChangeIso.inv = _
  exact h0'.trans (hI'.trans (hC'.trans hT'))

noncomputable def descendedTargetGenericComparisonHom
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    ICMGeometry.genericFibre Q.descendedComponent.structureMorphism ⟶
      C.targetComponentOverBase.carrier :=
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  hq.desc
    ((Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
      Limits.pullback.fst
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap) (by
      intro sigma _
      rw [← Category.assoc,
        Q.descendedTargetGenericComparisonOverExtension_equivariant I A K]
      simp)

@[reassoc (attr := simp)]
theorem descendedTargetGenericComparisonHom_projection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Limits.pullback.fst
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap ≫
      Q.descendedTargetGenericComparisonHom I A K =
    (Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
      Limits.pullback.fst
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  let g := (Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
    Limits.pullback.fst
      (C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism)
      E.base.genericMap
  have hg : ∀ sigma ∈ (⊤ : Subgroup E.group),
      (E.genericBaseChangeAction
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma).toHom ≫ g = g := by
    intro sigma _
    dsimp only [g]
    rw [← Category.assoc,
      Q.descendedTargetGenericComparisonOverExtension_equivariant I A K]
    simp
  simpa [descendedTargetGenericComparisonHom, hq, g] using hq.proj_desc g hg

theorem descendedTargetGenericComparisonOverExtension_inv_equivariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) (sigma : E.group) :
    (E.genericBaseChangeAction
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism) sigma).toHom ≫
        (Q.descendedTargetGenericComparisonOverExtension I A K).inv =
      (Q.descendedTargetGenericComparisonOverExtension I A K).inv ≫
        (E.genericBaseChangeAction
          (ICMGeometry.genericFibreStruct
            Q.descendedComponent.structureMorphism) sigma).toHom := by
  apply (cancel_mono
    (Q.descendedTargetGenericComparisonOverExtension I A K).hom).mp
  simp only [Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id]
  rw [Q.descendedTargetGenericComparisonOverExtension_equivariant I A K]
  simp

noncomputable def descendedTargetGenericComparisonInv
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    C.targetComponentOverBase.carrier ⟶
      ICMGeometry.genericFibre Q.descendedComponent.structureMorphism :=
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor C.targetComponentOverBase.carrier
      (C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism))
  hq.desc
    ((Q.descendedTargetGenericComparisonOverExtension I A K).inv ≫
      Limits.pullback.fst
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap) (by
      intro sigma _
      rw [← Category.assoc,
        Q.descendedTargetGenericComparisonOverExtension_inv_equivariant I A K]
      simp)

@[reassoc (attr := simp)]
theorem descendedTargetGenericComparisonInv_projection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Limits.pullback.fst
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap ≫
      Q.descendedTargetGenericComparisonInv I A K =
    (Q.descendedTargetGenericComparisonOverExtension I A K).inv ≫
      Limits.pullback.fst
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor C.targetComponentOverBase.carrier
      (C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism))
  let g := (Q.descendedTargetGenericComparisonOverExtension I A K).inv ≫
    Limits.pullback.fst
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism)
      E.base.genericMap
  have hg : ∀ sigma ∈ (⊤ : Subgroup E.group),
      (E.genericBaseChangeAction
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism) sigma).toHom ≫ g = g := by
    intro sigma _
    dsimp only [g]
    rw [← Category.assoc,
      Q.descendedTargetGenericComparisonOverExtension_inv_equivariant I A K]
    simp
  simpa [descendedTargetGenericComparisonInv, hq, g] using hq.proj_desc g hg

theorem descendedTargetGenericComparisonHom_inv
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.descendedTargetGenericComparisonHom I A K ≫
        Q.descendedTargetGenericComparisonInv I A K =
      𝟙 (ICMGeometry.genericFibre
        Q.descendedComponent.structureMorphism) := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  apply hq.hom_ext
  simp

theorem descendedTargetGenericComparisonInv_hom
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.descendedTargetGenericComparisonInv I A K ≫
        Q.descendedTargetGenericComparisonHom I A K =
      𝟙 C.targetComponentOverBase.carrier := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor C.targetComponentOverBase.carrier
      (C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism))
  apply hq.hom_ext
  simp

noncomputable def descendedTargetGenericComparison
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    ICMGeometry.genericFibre Q.descendedComponent.structureMorphism ≅
      C.targetComponentOverBase.carrier where
  hom := Q.descendedTargetGenericComparisonHom I A K
  inv := Q.descendedTargetGenericComparisonInv I A K
  hom_inv_id := Q.descendedTargetGenericComparisonHom_inv I A K
  inv_hom_id := Q.descendedTargetGenericComparisonInv_hom I A K

theorem descendedTargetGenericComparison_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedTargetGenericComparison I A K).hom ≫
        C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  apply hq.hom_ext
  simp only [descendedTargetGenericComparison,
    Q.descendedTargetGenericComparisonHom_projection_assoc]
  rw [Limits.pullback.condition]
  rw [← Category.assoc
    (Q.descendedTargetGenericComparisonOverExtension I A K).hom,
    Q.descendedTargetGenericComparisonOverExtension_over I A K]
  exact Limits.pullback.condition.symm

/-- The inverse descended comparison is also over the target reflex field. -/
theorem descendedTargetGenericComparison_inv_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedTargetGenericComparison I A K).inv ≫
        ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism =
      C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism := by
  rw [← Q.descendedTargetGenericComparison_over I A K]
  simp

/-- Transport the natural target-component stabilizer action to the generic
fibre of the Mumford-descended component. -/
noncomputable def descendedGenericStabilizerAction
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    FiniteLevel.HeckeAction H.stabilizer
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism) :=
  Va3GenericComponentComparison.transportAction
    (Q.descendedTargetGenericComparison I A K).symm
    (Q.descendedTargetGenericComparison_inv_over I A K) H.genericAction

/-- The transported generic action is conjugation by the proved component
comparison, so it is exactly the natural target Shimura action. -/
theorem descendedGenericStabilizerAction_toHom
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) (gamma : H.stabilizer) :
    (Q.descendedGenericStabilizerAction I A K H gamma).toHom =
      (Q.descendedTargetGenericComparison I A K).hom ≫
        (H.genericAction gamma).toHom ≫
        (Q.descendedTargetGenericComparison I A K).inv := by
  rw [descendedGenericStabilizerAction,
    Va3GenericComponentComparison.transportAction_toHom]
  rfl

/-- **The target component stabilizer acts on `C_p`.**

The source component is healthy over the target base by restriction of its
known healthiness. Extend each generic action element after precomposition
with the finite etale Galois quotient, then descend the invariant extension.
EP uniqueness on that healthy cover supplies all action laws. Neither
smoothness nor a new healthiness-descent assumption for `C_p` is used. -/
noncomputable def descendedStabilizerAction
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    FiniteLevel.HeckeAction H.stabilizer
      Q.descendedComponent.structureMorphism := by
  haveI := Q.projection_etale I A K
  haveI := Q.projection_surjective I A K
  exact ICMGeometry.extendGenericActionOfHealthyQuotient
    D.targetGenericShimuraVariety.testClass
    Q.descendedComponent.structureMorphism
    (E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap)
    (A.targetHealthyBaseChange.restrict _
      (E.sourceComponent_healthy A I.sourceComponent))
    (I.descendedComponent_extensionProperty A K Q)
    Q.projection (by
      simpa only [Va3FiniteGaloisBase.sourceComponentStructure, Category.assoc] using
        Q.projection_over)
    (I.componentAction A) Q.projection_isQuotient
    (Q.descendedGenericStabilizerAction I A K H)

/-- On generic fibres, the integral stabilizer action is the transported
natural action with which the construction began. -/
theorem descendedStabilizerAction_generic
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) (gamma : H.stabilizer) :
    ICMGeometry.genericFibreMap
        (Q.descendedStabilizerAction I A K H gamma).toHom
        (FiniteLevel.AutOver.toHom_over
          (Q.descendedStabilizerAction I A K H gamma)) =
      (Q.descendedGenericStabilizerAction I A K H gamma).toHom := by
  haveI := Q.projection_etale I A K
  haveI := Q.projection_surjective I A K
  exact ICMGeometry.extendGenericActionOfHealthyQuotient_generic
    D.targetGenericShimuraVariety.testClass
    Q.descendedComponent.structureMorphism
    (E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap)
    (A.targetHealthyBaseChange.restrict _
      (E.sourceComponent_healthy A I.sourceComponent))
    (I.descendedComponent_extensionProperty A K Q)
    Q.projection (by
      simpa only [Va3FiniteGaloisBase.sourceComponentStructure, Category.assoc] using
        Q.projection_over)
    (I.componentAction A) Q.projection_isQuotient
    (Q.descendedGenericStabilizerAction I A K H) gamma

/-- **Va3's compact-open quotient of the descended component.**

This is the remaining canonical-continuity input in the reduction to Va3
3.3.2.  It carries an actual categorical quotient by `𝒽₀`, and the
actual finite-etale tower and limit realization asserting that `C_p` is a
pro-etale cover of that quotient.  Smoothness and finite type are stated on
the actual quotient structure morphism.  It contains no ambient open
immersion, normalization, global target model, or ICM conclusion. -/
structure Va3TargetComponentCompactQuotientData
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) where
  quotient : FiniteLevel.FiniteLevelQuotient
    (Q.descendedStabilizerAction I A K H) H.compactOpen.toSubgroup
  /-- Deligne continuity: the quotient projection is exhibited as the limit
  of an actual cofiltered tower of actual etale covers. -/
  realization : ProEtale.VasiuProEtaleCoverData quotient.proj
  /-- The compact quotient is smooth over the target reflex ring. -/
  quotient_smooth : Smooth quotient.structMor
  /-- The compact quotient is locally of finite type. -/
  quotient_locallyOfFiniteType : LocallyOfFiniteType quotient.structMor
  /-- Together with local finite type, this is finite type over the target
  reflex ring. -/
  quotient_quasiCompact : QuasiCompact quotient.structMor

namespace Va3TargetComponentCompactQuotientData

/-- The actual compact-open quotient projection is a Vasiu pro-etale cover,
derived from its carried tower and limit realization. -/
theorem projection_proEtale
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    ProEtale.IsVasiuProEtaleCover R.quotient.proj :=
  ⟨R.realization⟩

/-- In particular the compact-open quotient projection is surjective. -/
theorem projection_surjective
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    Surjective R.quotient.proj :=
  R.projection_proEtale.surjective

/-- In particular the compact-open quotient projection is flat: the
Deligne-continuity clause of Va3 6.2.3 says that it is a pro-étale *cover*,
and a cover is faithfully flat. -/
theorem projection_flat
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    Flat R.quotient.proj :=
  R.projection_proEtale.flat

/-- The quotient projection is automatically a morphism over the target
reflex ring by the categorical quotient universal property. -/
theorem projection_over
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    R.quotient.proj ≫ R.quotient.structMor =
      Q.descendedComponent.structureMorphism :=
  R.quotient.proj_structMor

end Va3TargetComponentCompactQuotientData

/-- **The integral component-induction model.**  This is the disjoint union
of one copy of the Mumford-descended component `C_p` for every distinct
ambient Hecke translate of its generic fibre. -/
noncomputable def componentInducedTargetModel
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    IntegralModelScheme D.targetPrime.localRing where
  carrier := ∐ fun _ : H.OrbitComponent => Q.descendedComponent.carrier
  structureMorphism := Limits.Sigma.desc fun _ : H.OrbitComponent =>
    Q.descendedComponent.structureMorphism

/-- Smoothness of `C_p` assembles over the disjoint component coproduct. -/
theorem componentInducedTargetModel_smooth
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    Smooth (Q.componentInducedTargetModel I A K H).structureMorphism := by
  apply IsZariskiLocalAtSource.sigmaDesc
  intro U
  exact Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K)

/-- **The generic fibre of the integral component-induction model is the
full target Shimura variety.**  Base change first distributes over the
coproduct, each generic component is identified with the selected target
component, and Va3 3.3.2 identifies their Hecke translates with the ambient
Shimura variety. -/
noncomputable def componentInducedTargetGenericIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    ICMGeometry.genericFibre
        (Q.componentInducedTargetModel I A K H).structureMorphism ≅
      D.targetGenericShimuraVariety.carrier :=
  (ICMGeometry.sigmaPullbackIso
      (fun _ : H.OrbitComponent => Q.descendedComponent.carrier)
      (fun _ : H.OrbitComponent => Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericInclusion D.targetPrime.localRing)).symm ≪≫
    Limits.Sigma.mapIso
      (fun _ : H.OrbitComponent =>
        Q.descendedTargetGenericComparison I A K) ≪≫
    asIso (Va3TargetComponentStabilizerData.componentInductionMap H)

/-- The assembled generic-fibre isomorphism respects the target reflex-field
structure morphisms. -/
theorem componentInducedTargetGenericIso_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    (Q.componentInducedTargetGenericIso I A K H).hom ≫
        D.targetGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct
        (Q.componentInducedTargetModel I A K H).structureMorphism := by
  apply (cancel_epi (ICMGeometry.sigmaPullbackIso
    (fun _ : H.OrbitComponent => Q.descendedComponent.carrier)
    (fun _ : H.OrbitComponent => Q.descendedComponent.structureMorphism)
    (ICMGeometry.genericInclusion D.targetPrime.localRing)).hom).mp
  apply Limits.Sigma.hom_ext _ _ fun U => ?_
  simp [componentInducedTargetGenericIso, componentInducedTargetModel,
    ICMGeometry.genericFibreStruct]
  simpa only [Category.assoc] using
    Q.descendedTargetGenericComparison_over I A K

/-- **The descended generic-component isomorphism is the generic restriction
of the actual descended morphism to `M_{O_(v₂)}`.**

This is the source deduction immediately after effective Galois descent in
Va3 Lemma 6.2.3.  The canonical compatibility is known on `C''_p` over the
finite Galois field; the actual generic scalar-extension torsor is an
effective quotient, so equality descends to the target reflex field.  No
normalization or open-component conclusion is used. -/
theorem descendedTargetGenericComparison_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedTargetGenericComparison I A K).hom ≫
        C.targetComponentOverBase.inclusion ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism ≫
        Q.descendedToAmbient I A K := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  apply hq.hom_ext
  simp only [descendedTargetGenericComparison,
    Q.descendedTargetGenericComparisonHom_projection_assoc]
  have hcomponent :
      C.targetComponentBaseChangeIso.inv ≫
          Limits.pullback.fst
            (C.targetComponentOverBase.inclusion ≫
              D.targetGenericShimuraVariety.structureMorphism)
            E.base.genericMap ≫
          C.targetComponentOverBase.inclusion =
        C.targetComponent.inclusion ≫
          Limits.pullback.fst
            D.targetGenericShimuraVariety.structureMorphism
            E.base.genericMap := by
    apply (cancel_epi C.targetComponentBaseChangeIso.hom).mp
    simp only [Iso.hom_inv_id_assoc]
    rw [← Category.assoc C.targetComponentBaseChangeIso.hom,
      C.targetComponentBaseChangeIso_commutes,
      E.targetComponentOverExtensionMap_fst]
  -- Syntactic unfolding; a `change` here cost ~40 s of kernel defeq checking.
  simp only [descendedTargetGenericComparisonOverExtension, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  have hcomponentAmbient := congrArg (fun z => z ≫
    (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom) hcomponent
  simp only [Category.assoc] at hcomponentAmbient ⊢
  rw [hcomponentAmbient]
  rw [← K.targetAmbientMap_eq]
  rw [← Q.projection_descendedToAmbient I A K]
  have hprojection := congrArg (fun z => z ≫
      Q.descendedToAmbient I A K)
    (Q.descendedGenericOverExtensionIso_proj_projection I A K)
  simpa only [Category.assoc] using hprojection

/-- **The generic fibre of the Mumford-descended component is a connected
component of the target generic Shimura variety.**

This is the next source deduction in Va3 Lemma 6.2.3 after the descended
generic comparison and its compatibility with `descendedToAmbient`: the
descended component `C_p` has generic fibre carried isomorphically onto the
selected component `C`, so it is itself a genuine connected component of
`Sh(G₂,X₂)/H_{2p}` over the target reflex field.  It is this component in
which the normalization is subsequently taken.

Nothing here assumes normalization, an open component of the constructed
target normalization, or any ICM conclusion. -/
noncomputable def descendedGenericComponent
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    SchemeConnectedComponent D.targetGenericShimuraVariety.carrier where
  carrier := ICMGeometry.genericFibre Q.descendedComponent.structureMorphism
  inclusion := (Q.descendedTargetGenericComparison I A K).hom ≫
    C.targetComponentOverBase.inclusion
  isOpenImmersion := by
    haveI := C.targetComponentOverBase.isOpenImmersion
    infer_instance
  isClosedImmersion := by
    haveI := C.targetComponentOverBase.isClosedImmersion
    infer_instance
  point := (Q.descendedTargetGenericComparison I A K).inv.base
    C.targetComponentOverBase.point
  range_eq_connectedComponent := by
    have hsurj : Function.Surjective
        (Q.descendedTargetGenericComparison I A K).hom.base :=
      (Scheme.homeoOfIso (Q.descendedTargetGenericComparison I A K)).surjective
    have he : ∀ x, (Q.descendedTargetGenericComparison I A K).hom.base
        ((Q.descendedTargetGenericComparison I A K).inv.base x) = x := fun x =>
      (Scheme.homeoOfIso
        (Q.descendedTargetGenericComparison I A K)).apply_symm_apply x
    have hrange : Set.range
        ((Q.descendedTargetGenericComparison I A K).hom ≫
          C.targetComponentOverBase.inclusion).base
        = Set.range C.targetComponentOverBase.inclusion.base := by
      rw [Scheme.Hom.comp_base]
      exact (hsurj.range_comp _)
    have hpt : ((Q.descendedTargetGenericComparison I A K).hom ≫
        C.targetComponentOverBase.inclusion).base
          ((Q.descendedTargetGenericComparison I A K).inv.base
            C.targetComponentOverBase.point)
        = C.targetComponentOverBase.inclusion.base
            C.targetComponentOverBase.point := by
      show C.targetComponentOverBase.inclusion.base
          ((Q.descendedTargetGenericComparison I A K).hom.base
            ((Q.descendedTargetGenericComparison I A K).inv.base
              C.targetComponentOverBase.point))
        = C.targetComponentOverBase.inclusion.base
            C.targetComponentOverBase.point
      rw [he]
    rw [hrange, hpt]
    exact C.targetComponentOverBase.range_eq_connectedComponent

/-- The descended generic component lies over the target reflex field. -/
theorem descendedGenericComponent_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericComponent I A K).inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism := by
  simpa only [descendedGenericComponent, Category.assoc] using
    Q.descendedTargetGenericComparison_over I A K

/-- **The descended component maps to `M_{O_(v₂)}` compatibly with its
generic component.**  This is `descendedTargetGenericComparison_toAmbient`
stated against `descendedGenericComponent`, which is the form the
normalization step consumes: the generic fibre of `C_p`, viewed inside
`Sh(G₂,X₂)/H_{2p}` through its own connected component, followed by the
generic-to-model map, is the generic restriction of `descendedToAmbient`. -/
theorem descendedGenericComponent_inclusion_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericComponent I A K).inclusion ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism ≫
        Q.descendedToAmbient I A K := by
  simpa only [descendedGenericComponent, Category.assoc] using
    Q.descendedTargetGenericComparison_toAmbient I A K

/-! ### The relative normalization comparison for the descended component

The preceding integrality theorem and generic-factorization equation now put
`C_p` under Mathlib's universal property of relative normalization.  The
resulting morphism is the canonical integral comparison. The following
finite-transition limit argument supplies relative normality without
component smoothness. -/

/-- The normalization datum for the selected target generic component.  Its
generic object is literally the generic fibre of `C_p`, mapped into the
ambient target-prime model through the proved component inclusion. -/
noncomputable def descendedGenericComponentNormalizationData
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    SchemeNormalization.SchemeNormalizationData
      (ICMGeometry.baseScheme D.targetPrime.localRing) where
  model := D.baseModelOverTargetPrime.carrier
  modelToBase := D.baseModelOverTargetPrime.structureMorphism
  generic := (Q.descendedGenericComponent I A K).carrier
  genericToModel := (Q.descendedGenericComponent I A K).inclusion ≫
    (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom

/-- The actual descended component is relatively normal in its generic
fibre over the target DVR. Finite-transition limit geometry supplies
normalization upstairs; smooth base change and fpqc descent supply the
component and quotient steps. No component-smoothness proof is used. -/
theorem descendedComponent_genericFibre_isNormalization
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    letI : QuasiCompact (ICMGeometry.genericFibreProj
        Q.descendedComponent.structureMorphism) := by
      change QuasiCompact (Limits.pullback.fst _ (ICMGeometry.genericInclusion _))
      infer_instance
    letI : QuasiSeparated (ICMGeometry.genericFibreProj
        Q.descendedComponent.structureMorphism) := by
      change QuasiSeparated (Limits.pullback.fst _ (ICMGeometry.genericInclusion _))
      infer_instance
    SchemeNormalization.IsNormalizationOfIn
      (ICMGeometry.genericFibreProj Q.descendedComponent.structureMorphism)
      (𝟙 Q.descendedComponent.carrier) := by
  let Bm := D.arithmeticBaseMap
  let fM := D.coverModel.structureMorphism
  let fM' := ICMBaseChange.baseChangeStruct Bm fM
  have hπ := D.coverAllLevel.projPresentation.of_isPullback
    (ICMBaseChange.isPullback_baseChangeMap Bm D.coverAllLevel.proj
      (show D.coverAllLevel.proj ≫ fM = D.coverAllLevel.structureMorphism from rfl))
  have hfM' : Smooth fM' :=
    ICMBaseChange.baseChange_smooth Bm fM D.coverModel_isSmoothIntegralModel.smooth
  have htop := hπ.genericFibreProj_isNormalization_id fM' hfM'
  dsimp only [fM'] at htop
  rw [ICMBaseChange.baseChangeMap_struct] at htop
  haveI : QuasiCompact (ICMGeometry.genericFibreProj
      D.coverAllLevelOverTargetPrime.structureMorphism) := by
    change QuasiCompact (Limits.pullback.fst _ (ICMGeometry.genericInclusion _))
    infer_instance
  haveI : QuasiSeparated (ICMGeometry.genericFibreProj
      D.coverAllLevelOverTargetPrime.structureMorphism) := by
    change QuasiSeparated (Limits.pullback.fst _ (ICMGeometry.genericInclusion _))
    infer_instance
  change SchemeNormalization.IsNormalizationOfIn
    (ICMGeometry.genericFibreProj D.coverAllLevelOverTargetPrime.structureMorphism)
    (𝟙 D.coverAllLevelOverTargetPrime.carrier) at htop
  have hEetale : Etale E.sourceModelToCoverModelOverTargetPrime :=
    MorphismProperty.of_isPullback (P := @Etale)
      E.sourceModelToCoverModelOverTargetPrime_isPullback.flip
      (inferInstance : Etale E.base.baseMap)
  letI := hEetale
  have hsourceModel :=
    GenericFibreNormalization.genericFibreProj_isNormalization_id_of_smooth
      E.sourceModelToCoverModelOverTargetPrime
      E.sourceModelToCoverModelOverTargetPrime_struct
      (inferInstance : Smooth E.sourceModelToCoverModelOverTargetPrime) htop
  let rC := E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap
  have hinc : I.sourceComponent.inclusion ≫
      (E.sourceModel.structureMorphism ≫ E.base.baseMap) = rC := by
    simp only [rC, Va3FiniteGaloisBase.sourceComponentStructure, Category.assoc]
  have hcomponent :=
    GenericFibreNormalization.genericFibreProj_isNormalization_id_of_smooth
      I.sourceComponent.inclusion hinc
      (inferInstance : Smooth I.sourceComponent.inclusion) hsourceModel
  let r := Q.descendedComponent.structureMorphism
  let j := ICMGeometry.genericFibreProj r
  let jC := ICMGeometry.genericFibreProj rC
  haveI : QuasiCompact j := by dsimp [j, ICMGeometry.genericFibreProj]; infer_instance
  haveI : QuasiSeparated j := by dsimp [j, ICMGeometry.genericFibreProj]; infer_instance
  haveI : QuasiCompact jC := by dsimp [jC, ICMGeometry.genericFibreProj]; infer_instance
  haveI : QuasiSeparated jC := by dsimp [jC, ICMGeometry.genericFibreProj]; infer_instance
  have hq : Q.projection ≫ r = rC := by
    simpa only [r, rC, Va3FiniteGaloisBase.sourceComponentStructure,
      Category.assoc] using Q.projection_over
  have hpb := GenericFibreNormalization.isPullback_genericFibreMap Q.projection hq
  have hcomp : hpb.isoPullback.inv ≫ jC = Limits.pullback.snd j Q.projection :=
    hpb.isoPullback_inv_snd
  have hnormalized : SchemeNormalization.IsNormalizationOfIn
      (Limits.pullback.snd j Q.projection) (𝟙 I.sourceComponent.carrier) := by
    have h := SchemeNormalization.IsNormalizationOfIn.generic_precompose_iso
      jC hcomponent hpb.isoPullback.symm
    convert h using 1
    exact hcomp.symm
  letI : IsFinite Q.projection := Q.projection_isFinite I A K
  letI : Etale Q.projection := Q.projection_etale I A K
  letI : Surjective Q.projection := Q.projection_surjective I A K
  exact SchemeNormalization.isNormalizationOfIn_id_of_smooth_surjective_baseChange
    j Q.projection hnormalized

/-- **The Mumford-descended component is the relative normalization of
the ambient target model in its selected generic component.** Finite-transition
limit geometry and fpqc descent identify its own generic-fibre normalization, and the
proved integrality of `C_p ⟶ M_{O_(v₂)}` then gives the claim by
transitivity of relative normalization. -/
theorem descendedToAmbient_isNormalization
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    SchemeNormalization.IsNormalizationOfIn
      (Q.descendedGenericComponentNormalizationData I A K).genericToModel
      (Q.descendedToAmbient I A K) := by
  let r := Q.descendedComponent.structureMorphism
  let j := ICMGeometry.genericFibreProj r
  let q := Q.descendedToAmbient I A K
  letI : QuasiCompact (ICMGeometry.genericInclusion
      D.targetPrime.localRing) :=
    genericInclusion_quasiCompact D.targetPrime.localRing
  letI : QuasiSeparated (ICMGeometry.genericInclusion
      D.targetPrime.localRing) :=
    genericInclusion_quasiSeparated D.targetPrime.localRing
  letI : QuasiCompact j := by
    change QuasiCompact (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  letI : QuasiSeparated j := by
    change QuasiSeparated (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  have hj : SchemeNormalization.IsNormalizationOfIn j
      (𝟙 Q.descendedComponent.carrier) :=
    Q.descendedComponent_genericFibre_isNormalization I A K
  letI : IsIntegralHom q := Q.descendedToAmbient_integral I A K
  have h := SchemeNormalization.IsNormalizationOfIn.comp_integral_id j q hj
  convert h using 1
  exact Q.descendedGenericComponent_inclusion_toAmbient I A K

/-- The canonical map from the relative normalization of the ambient model in
the selected generic component to the Mumford-descended integral component.
It exists because `descendedToAmbient` is now proved integral. -/
noncomputable def normalizationToDescendedComponent
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericComponentNormalizationData I A K).normalization ⟶
      Q.descendedComponent.carrier := by
  letI : IsIntegralHom (Q.descendedToAmbient I A K) :=
    Q.descendedToAmbient_integral I A K
  exact (Q.descendedGenericComponentNormalizationData I A K).desc
    (ICMGeometry.genericFibreProj
      Q.descendedComponent.structureMorphism)
    (Q.descendedToAmbient I A K)
    (Q.descendedGenericComponent_inclusion_toAmbient I A K)

/-- The canonical comparison lies over the ambient target-prime model. -/
theorem normalizationToDescendedComponent_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.normalizationToDescendedComponent I A K ≫
        Q.descendedToAmbient I A K =
      (Q.descendedGenericComponentNormalizationData I A K).nu := by
  letI : IsIntegralHom (Q.descendedToAmbient I A K) :=
    Q.descendedToAmbient_integral I A K
  exact (Q.descendedGenericComponentNormalizationData I A K).desc_comp
    (ICMGeometry.genericFibreProj
      Q.descendedComponent.structureMorphism)
    (Q.descendedToAmbient I A K)
    (Q.descendedGenericComponent_inclusion_toAmbient I A K)

/-- On the selected generic component, the canonical normalization comparison
is exactly the generic-fibre projection into `C_p`. -/
theorem toNormalization_normalizationToDescendedComponent
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericComponentNormalizationData I A K).toNormalization ≫
        Q.normalizationToDescendedComponent I A K =
      ICMGeometry.genericFibreProj
        Q.descendedComponent.structureMorphism := by
  letI : IsIntegralHom (Q.descendedToAmbient I A K) :=
    Q.descendedToAmbient_integral I A K
  exact (Q.descendedGenericComponentNormalizationData I A K).toNormalization_desc
    (ICMGeometry.genericFibreProj
      Q.descendedComponent.structureMorphism)
    (Q.descendedToAmbient I A K)
    (Q.descendedGenericComponent_inclusion_toAmbient I A K)

/-- The canonical normalization comparison is an isomorphism.  This is the
precise scheme-theoretic form of the relatively normal component identification
in Va3 Lemma 6.2.3. -/
theorem normalizationToDescendedComponent_isIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsIso (Q.normalizationToDescendedComponent I A K) := by
  let r := Q.descendedComponent.structureMorphism
  let j := ICMGeometry.genericFibreProj r
  let q := Q.descendedToAmbient I A K
  letI : QuasiCompact j := by
    change QuasiCompact (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  letI : QuasiSeparated j := by
    change QuasiSeparated (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  have hj : SchemeNormalization.IsNormalizationOfIn j
      (𝟙 Q.descendedComponent.carrier) :=
    Q.descendedComponent_genericFibre_isNormalization I A K
  letI : IsIntegralHom q := Q.descendedToAmbient_integral I A K
  change IsIso
    (((Q.descendedGenericComponentNormalizationData I A K).genericToModel
      ).normalizationDesc j q
        (Q.descendedGenericComponent_inclusion_toAmbient I A K))
  exact SchemeNormalization.normalizationDesc_isIso_of_factorization
    (Q.descendedGenericComponentNormalizationData I A K).genericToModel
    j q (Q.descendedGenericComponent_inclusion_toAmbient I A K) hj

end Va3EffectiveGaloisComponentDescent
end VasiuICM

#print axioms VasiuICM.Va3EffectiveGaloisComponentDescent.descendedToAmbient_integral

#print axioms VasiuICM.Va3EffectiveGaloisComponentDescent.descendedComponent_genericFibre_isNormalization
