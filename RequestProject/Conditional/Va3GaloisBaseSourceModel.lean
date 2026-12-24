import RequestProject.Conditional.CorrectedPreabelianTransferDataCore

/-!
Va3 Lemma 6.2.3: strict henselization, connected components, the finite Galois base, source extension data and the source model (split out of `CorrectedPreabelianTransferSourceData`).
-/

namespace VasiuICM

universe u v w

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

attribute [local instance] genericInclusion_quasiCompact
  genericInclusion_quasiSeparated

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

/-! ## 7. The remaining transfer theorem of the source

GST §8.2.4 deduces its claim from "the proof of either [Va3, Lem. 6.2.3] or
[Va6, Prop. 2.4.3]".  That theorem is not proved in this repository.  It is
isolated here as one implication whose hypotheses are exactly the actual objects
GST lists.  The target generic morphism and target relative normalization are
already constructed above; its conclusion supplies the descended component,
pro-étale factorization, and target ICM assertion.  No target
integral canonical model is supplied as data. -/

/-- The scheme-normalization datum attached to an actual target generic
Shimura morphism.  Its normalization is constructed by Mathlib; it is not an
output or hypothesis of the Va3 transfer boundary. -/
noncomputable def CorrectedPreabelianTransferData.targetNormalizationData
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    SchemeNormalization.SchemeNormalizationData
      (ICMGeometry.baseScheme D.targetPrime.localRing) where
  model := D.baseModelOverTargetPrime.carrier
  modelToBase := D.baseModelOverTargetPrime.structureMorphism
  generic := D.targetGenericShimuraVariety.carrier
  genericToModel := g.hom

/-- The actual target model obtained by normalizing the target-prime ambient
model in the selected target Shimura variety. -/
noncomputable def CorrectedPreabelianTransferData.targetNormalizationModel
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    IntegralModelScheme D.targetPrime.localRing where
  carrier := (D.targetNormalizationData g).normalization
  structureMorphism := (D.targetNormalizationData g).structureMorphism

/-- The constructed target normalization morphism to the target-prime ambient
model. -/
noncomputable def CorrectedPreabelianTransferData.targetNormalizationMorphism
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    (D.targetNormalizationModel g).carrier ⟶ D.baseModelOverTargetPrime.carrier :=
  (D.targetNormalizationData g).nu

/-- The constructed target morphism is definitionally the relative
normalization in the supplied generic Shimura morphism. -/
theorem CorrectedPreabelianTransferData.targetNormalization_isNormalization
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    SchemeNormalization.IsNormalizationOfIn g.hom
      (D.targetNormalizationMorphism g) :=
  SchemeNormalization.isNormalizationOfIn_self g.hom

/-- The constructed target normalization morphism is integral before any use
of Va3 Lemma 6.2.3.  This is the hypothesis-free algebraic half of
normalization; the residual source theorem only has to identify the relevant
open-and-closed component and prove its pro-etale and extension properties. -/
theorem CorrectedPreabelianTransferData.targetNormalizationMorphism_integral
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    IsIntegralHom (D.targetNormalizationMorphism g) := by
  change IsIntegralHom (D.targetNormalizationData g).nu
  infer_instance

/-! ### Strict-henselian connected components in Va3 Lemma 6.2.3

Va3, Lemma 6.2.3 first uses `[Mi3, 4.7]` to know that the local reflex-ring
extensions at `p` are etale.  It then works over the common strict
henselization
`O_(v₂)^sh = O_(v₁)^sh` and compares connected components there.  Pinned
Mathlib has neither strict henselizations nor representability of connected
components of schemes.  The following layer therefore supplies exactly the
missing actual carriers, without supplying the component comparison or any
descent/ICM conclusion.

The deliberately external facts are:

* etaleness of the actual reflex-prime map, cited exactly to `[Mi3, 4.7]` as
  in Va3, Lemma 6.2.3 (J. S. Milne, *Shimura Varieties and Motives*, Proc.
  Symp. Pure Math. 55 (1994), Part 2, Section 4.7);
* existence and healthy-test-class base-change properties of the common
  strict henselization (EGA IV, Section 18.8, together with Va3 3.2.2(4) and
  3.2.3.3 for the healthy-regular test class).

Everything after those facts below is an actual construction of schemes,
components, and isomorphisms over an actual common base. -/

/-- **The common strict henselization used in Va3, Lemma 6.2.3.**

The single `carrier` expresses the source equality
`O_(v₂)^sh = O_(v₁)^sh`.  The target leg is an actual arithmetic base map;
the source leg is defined below as its composite with the already constructed
map `O_(v₁) -> O_(v₂)`.  Strict henselianity is represented by henselianity
and a separably closed residue field.  The two cartesian and healthy-base-
change fields are the precise standard properties needed to base change the
two actual integral models.  No connected component, comparison isomorphism,
descent datum, open component, or target ICM is present. -/
structure Va3CommonStrictHenselization {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  /-- `[Mi3, 4.7]`: the actual map of local reflex bases is etale. -/
  reflexPrimeMap_etale : Etale D.arithmeticBaseMap.baseMap
  /-- The common ring `O_(v₂)^sh = O_(v₁)^sh`. -/
  carrier : Type
  [commRing : CommRing carrier]
  [localRing : IsLocalRing carrier]
  /-- A strict henselization of the Noetherian reflex DVR remains
  Noetherian (Stacks Project, Tag `07QL`, Lemma 15.46.3). -/
  [noetherian : IsNoetherianRing carrier]
  [henselian : HenselianLocalRing carrier]
  [residueSepClosed : IsSepClosed (IsLocalRing.ResidueField carrier)]
  /-- Healthy regular test schemes over the common strict henselization. -/
  testClass : ICMGeometry.HealthyRegularTestClass carrier
  /-- The actual target leg `Spec O_(v₂)^sh -> Spec O_(v₂)`. -/
  targetBase : ICMBaseChange.ArithmeticBaseMap D.targetPrime.localRing carrier
  /-- A strict henselization of the local reflex ring is faithfully flat over
  that ring (EGA IV, Section 18.8). -/
  [targetBase_flat : Flat targetBase.baseMap]
  /-- The faithfully flat strict-henselization map is surjective on spectra. -/
  [targetBase_surjective : Surjective targetBase.baseMap]
  /-- Its generic-point square is cartesian. -/
  targetCartesian : ICMBaseChange.IsCartesian targetBase
  /-- Healthy regular tests base change along the target leg. -/
  targetHealthyBaseChange : ICMBaseChange.HealthyRegularBaseChangeTheorem
    D.targetGenericShimuraVariety.testClass testClass targetBase
  /-- The composite source leg also has a cartesian generic-point square. -/
  sourceCartesian : ICMBaseChange.IsCartesian
    (ICMBaseChange.ArithmeticBaseMap.comp D.arithmeticBaseMap targetBase)
  /-- Healthy regular tests base change along the composite source leg. -/
  sourceHealthyBaseChange : ICMBaseChange.HealthyRegularBaseChangeTheorem
    D.coverGenericShimuraVariety.testClass testClass
      (ICMBaseChange.ArithmeticBaseMap.comp D.arithmeticBaseMap targetBase)

attribute [instance] Va3CommonStrictHenselization.commRing
  Va3CommonStrictHenselization.localRing
  Va3CommonStrictHenselization.noetherian
  Va3CommonStrictHenselization.henselian
  Va3CommonStrictHenselization.residueSepClosed
  Va3CommonStrictHenselization.targetBase_flat
  Va3CommonStrictHenselization.targetBase_surjective

namespace Va3CommonStrictHenselization

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}

/-- The actual source leg `Spec O^sh -> Spec O_(v₁)`, obtained by composing
the target strict-henselization leg with `Spec O_(v₂) -> Spec O_(v₁)`. -/
noncomputable def sourceBase (H : Va3CommonStrictHenselization D) :
    ICMBaseChange.ArithmeticBaseMap D.basePrime.localRing H.carrier :=
  ICMBaseChange.ArithmeticBaseMap.comp D.arithmeticBaseMap H.targetBase

/-- On integral bases the common source leg is literally the displayed
composite from Va3, Lemma 6.2.3. -/
theorem sourceBase_baseMap (H : Va3CommonStrictHenselization D) :
    H.sourceBase.baseMap = H.targetBase.baseMap ≫ D.arithmeticBaseMap.baseMap :=
  rfl

/-- The same literal compatibility holds on generic bases. -/
theorem sourceBase_genericMap (H : Va3CommonStrictHenselization D) :
    H.sourceBase.genericMap =
      H.targetBase.genericMap ≫ D.arithmeticBaseMap.genericMap :=
  rfl

/-- The package really gives a strictly henselian local ring: henselianity
and separable closedness of the residue field are usable typeclass facts. -/
theorem isStrictHenselian (H : Va3CommonStrictHenselization D) :
    HenselianLocalRing H.carrier ∧
      IsSepClosed (IsLocalRing.ResidueField H.carrier) :=
  ⟨inferInstance, inferInstance⟩

/-- The actual base change of the existing Hodge-cover model to the common
strict henselization. -/
noncomputable def sourceModel (H : Va3CommonStrictHenselization D) :
    IntegralModelScheme H.carrier where
  carrier := ICMBaseChange.baseChangeModel H.sourceBase
    D.coverAllLevel.structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct H.sourceBase
    D.coverAllLevel.structureMorphism

/-- The actual base change of the constructed target normalization to the
same common strict henselization. -/
noncomputable def targetModel (H : Va3CommonStrictHenselization D)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) : IntegralModelScheme H.carrier where
  carrier := ICMBaseChange.baseChangeModel H.targetBase
    (D.targetNormalizationModel g).structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct H.targetBase
    (D.targetNormalizationModel g).structureMorphism

end Va3CommonStrictHenselization

/-- **An actual represented connected component of an actual scheme.**

The range equation prevents an arbitrary open-and-closed subscheme from
being called a component: its underlying range must be the genuine
topological connected component of the image of an actual point.  The two
immersion fields say that this component is represented by an actual
open-and-closed subscheme, exactly as used in Va3, Lemma 6.2.3. -/
structure SchemeConnectedComponent (X : Scheme.{0}) where
  /-- The actual component scheme. -/
  carrier : Scheme.{0}
  /-- Its actual inclusion in the ambient scheme. -/
  inclusion : carrier ⟶ X
  /-- A connected component of these smooth models is open. -/
  [isOpenImmersion : IsOpenImmersion inclusion]
  /-- It is also closed. -/
  [isClosedImmersion : IsClosedImmersion inclusion]
  /-- An actual point selecting the nonempty component. -/
  point : carrier
  /-- The represented range is exactly the genuine connected component. -/
  range_eq_connectedComponent :
    Set.range inclusion.base = connectedComponent (inclusion.base point)

attribute [instance] SchemeConnectedComponent.isOpenImmersion
  SchemeConnectedComponent.isClosedImmersion

namespace SchemeConnectedComponent

variable {X : Scheme.{0}}

/-- The represented component has a genuinely connected underlying range. -/
theorem range_isConnected (C : SchemeConnectedComponent X) :
    _root_.IsConnected (Set.range C.inclusion.base) := by
  rw [C.range_eq_connectedComponent]
  exact isConnected_connectedComponent

/-- The represented component has a genuinely clopen underlying range. -/
theorem range_isClopen (C : SchemeConnectedComponent X) :
    IsClopen (Set.range C.inclusion.base) :=
  ⟨C.inclusion.isClosedMap.isClosed_range,
    C.inclusion.isOpenMap.isOpen_range⟩

/-- A represented connected component has connected carrier.  The carrier is
homeomorphic to the represented range because its inclusion is an open
immersion, while that range is the genuine connected component selected in
the definition. -/
theorem connectedSpace (C : SchemeConnectedComponent X) :
    ConnectedSpace C.carrier := by
  rw [connectedSpace_iff_univ]
  refine ⟨⟨C.point, Set.mem_univ C.point⟩, ?_⟩
  rw [← C.inclusion.isOpenEmbedding.isInducing.isPreconnected_image,
    Set.image_univ]
  exact C.range_isConnected.2

end SchemeConnectedComponent

/-- An actual restriction of a scheme morphism which identifies one genuine
connected component with another.  The commuting equation prevents the
component isomorphism from being unrelated to the displayed ambient map. -/
structure SchemeConnectedComponentIsoAlong {X Y : Scheme.{0}}
    (f : X ⟶ Y) (C : SchemeConnectedComponent X)
    (C' : SchemeConnectedComponent Y) where
  /-- The actual isomorphism of the two component schemes. -/
  iso : C.carrier ≅ C'.carrier
  /-- It is exactly the restriction of the ambient morphism `f`. -/
  commutes : iso.hom ≫ C'.inclusion = C.inclusion ≫ f

/-- An actual isomorphism between two represented components over their
common arithmetic base.  The equation is the literal `O^sh`-linearity of the
comparison used in the last sentence of Va3, Lemma 6.2.3. -/
structure SchemeConnectedComponentIsoOver {O : Type} [CommRing O]
    (M N : IntegralModelScheme O)
    (C : SchemeConnectedComponent M.carrier)
    (C' : SchemeConnectedComponent N.carrier) where
  /-- The actual isomorphism of component schemes. -/
  iso : C.carrier ≅ C'.carrier
  /-- It is an isomorphism over `Spec O`. -/
  commutes : (iso.hom ≫ C'.inclusion) ≫ N.structureMorphism =
    C.inclusion ≫ M.structureMorphism

namespace SchemeConnectedComponentIsoOver

/-- Component comparison over a common base is symmetric. -/
noncomputable def symm {O : Type} [CommRing O]
    {M N : IntegralModelScheme O}
    {C : SchemeConnectedComponent M.carrier}
    {C' : SchemeConnectedComponent N.carrier}
    (e : SchemeConnectedComponentIsoOver M N C C') :
    SchemeConnectedComponentIsoOver N M C' C where
  iso := e.iso.symm
  commutes := by
    change (e.iso.inv ≫ C.inclusion) ≫ M.structureMorphism =
      C'.inclusion ≫ N.structureMorphism
    rw [Category.assoc, ← e.commutes]
    simp

end SchemeConnectedComponentIsoOver

/-! ### The finite Galois descent datum in Va3, Lemma 6.2.3

In the reverse implication of Va3, Lemma 6.2.3 (line 4712), Vasiu takes the
finite Galois extension of the target reflex base generated by the source
reflex base.  The source component after extension to that Galois base carries
a natural semilinear action, obtained from the extension property.  The group
law is exactly the cocycle condition.

The actual effectivity result used there is Mumford, *Abelian Varieties*,
Chapter III, Section 12, Theorem 1, pp. 111--112 (`[Mu1, p. 112]` in Va3): a
finite group action has a scheme quotient when every orbit is contained in an
affine open.  In the Galois-semilinear situation the quotient is the descended
scheme, and its pullback to the Galois base is the original component.

The following carriers expose all of those actual inputs and only the
descended scheme/base-change comparison as the cited output.  They contain no
open component of the target model, no pro-etale factorization, no extension-
property transfer, and no integral-canonical-model conclusion. -/

/-- **The actual finite Galois base cover in Va3, Lemma 6.2.3.**

`base` is the actual morphism from the Galois extension to the target reflex
base.  It is finite etale and surjective.  The finite group acts faithfully by
actual automorphisms over the target base, and the target base is its actual
categorical quotient.  Thus this is an actual Galois cover of schemes, not a
bare assertion that some field extension is Galois. -/
structure Va3FiniteGaloisBase (O : Type) [CommRing O] where
  /-- The ring of the finite Galois base extension. -/
  extensionRing : Type
  [extensionCommRing : CommRing extensionRing]
  /-- The normalization is taken in an actual finite Galois field extension,
  so its arithmetic ring is a domain. -/
  [extensionDomain : IsDomain extensionRing]
  /-- The actual Galois group. -/
  group : Type
  [groupStructure : Group group]
  [finiteGroup : Finite group]
  /-- The actual arithmetic base map, including its generic-point map. -/
  base : ICMBaseChange.ArithmeticBaseMap O extensionRing
  [finiteBaseMap : IsFinite base.baseMap]
  [etaleBaseMap : Etale base.baseMap]
  [surjectiveBaseMap : Surjective base.baseMap]
  /-- The actual action of the Galois group on the extension base over
  `Spec O`. -/
  action : FiniteLevel.HeckeAction group base.baseMap
  /-- The induced action on the fraction-field cover over the target
  fraction field.  This is the action used on the generic connected
  components in the Galois-descent argument. -/
  genericAction : FiniteLevel.HeckeAction group base.genericMap
  /-- The integral and generic Galois actions commute with the actual generic
  inclusion. -/
  genericAction_compatible : ∀ σ : group,
    (genericAction σ).toHom ≫ ICMGeometry.genericInclusion extensionRing =
      ICMGeometry.genericInclusion extensionRing ≫ (action σ).toHom
  /-- The displayed group is the actual automorphism group acting on the
  cover, rather than a group with a collapsed action. -/
  action_faithful : Function.Injective action
  /-- `Spec O` is the actual categorical quotient of the Galois base by the
  displayed action. -/
  base_isQuotient : FiniteLevel.IsFiniteLevelQuotient action ⊤ base.baseMap

attribute [instance] Va3FiniteGaloisBase.extensionCommRing
  Va3FiniteGaloisBase.extensionDomain
  Va3FiniteGaloisBase.groupStructure Va3FiniteGaloisBase.finiteGroup
  Va3FiniteGaloisBase.finiteBaseMap Va3FiniteGaloisBase.etaleBaseMap
  Va3FiniteGaloisBase.surjectiveBaseMap

namespace Va3FiniteGaloisBase

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}

/-! The canonical semilinear action on a scalar extension.  If `X` is over
the target fraction field, then `X ×_K L` carries the action induced by the
actual Galois action on `Spec L`.  The action is over `Spec K` and is
semilinear over `Spec L`. -/

/-- The automorphism of a generic scalar extension induced by one element of
the actual Galois group. -/
noncomputable def genericBaseChangeAut
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing)
    (σ : E.group) :
    FiniteLevel.AutOver
      (Limits.pullback.snd xK E.base.genericMap ≫ E.base.genericMap) := by
  let a := E.genericAction σ
  let aInv := E.genericAction σ⁻¹
  let e : Limits.pullback xK E.base.genericMap ≅
      Limits.pullback xK E.base.genericMap :=
    { hom := Limits.pullback.lift (Limits.pullback.fst xK E.base.genericMap)
        (Limits.pullback.snd xK E.base.genericMap ≫ a.toHom) (by
          rw [Category.assoc, FiniteLevel.AutOver.toHom_over]
          exact Limits.pullback.condition)
      inv := Limits.pullback.lift (Limits.pullback.fst xK E.base.genericMap)
        (Limits.pullback.snd xK E.base.genericMap ≫ aInv.toHom) (by
          rw [Category.assoc, FiniteLevel.AutOver.toHom_over]
          exact Limits.pullback.condition)
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · simp
        · simp [a, aInv]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · simp
        · simp [a, aInv] }
  -- Mathlib Dec 2026: `Aut` is a structure around the isomorphism.
  exact Aut.of <| Over.isoMk (f := Over.mk (Limits.pullback.snd xK E.base.genericMap ≫ E.base.genericMap)) (g := Over.mk (Limits.pullback.snd xK E.base.genericMap ≫ E.base.genericMap)) e (by simp [e, a])

@[simp]
theorem genericBaseChangeAut_toHom
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing)
    (σ : E.group) :
    (E.genericBaseChangeAut xK σ).toHom =
      Limits.pullback.lift (Limits.pullback.fst xK E.base.genericMap)
        (Limits.pullback.snd xK E.base.genericMap ≫
          (E.genericAction σ).toHom) (by
            rw [Category.assoc, FiniteLevel.AutOver.toHom_over]
            exact Limits.pullback.condition) := by
  rfl

/-- The canonical Galois action on the scalar extension of an actual scheme
over the target fraction field. -/
noncomputable def genericBaseChangeAction
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing) :
    FiniteLevel.HeckeAction E.group
      (Limits.pullback.snd xK E.base.genericMap ≫ E.base.genericMap) where
  toFun := E.genericBaseChangeAut xK
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    apply Limits.pullback.hom_ext
    · simp
    · simp
  map_mul' σ τ := by
    apply FiniteLevel.AutOver.toHom_injective
    apply Limits.pullback.hom_ext
    · simp
    · simp

@[reassoc (attr := simp)]
theorem genericBaseChangeAction_toHom_fst
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing)
    (σ : E.group) :
    (E.genericBaseChangeAction xK σ).toHom ≫
        Limits.pullback.fst xK E.base.genericMap =
      Limits.pullback.fst xK E.base.genericMap := by
  simp [genericBaseChangeAction]

@[reassoc (attr := simp)]
theorem genericBaseChangeAction_toHom_snd
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing)
    (σ : E.group) :
    (E.genericBaseChangeAction xK σ).toHom ≫
        Limits.pullback.snd xK E.base.genericMap =
      Limits.pullback.snd xK E.base.genericMap ≫
        (E.genericAction σ).toHom := by
  simp [genericBaseChangeAction]

/-- The map from the source reflex base to the Galois base, obtained through
the target reflex base exactly as in Va3, Lemma 6.2.3. -/
noncomputable def sourceBase
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    ICMBaseChange.ArithmeticBaseMap D.basePrime.localRing E.extensionRing :=
  ICMBaseChange.ArithmeticBaseMap.comp D.arithmeticBaseMap E.base

/-- The Galois action over the target reflex base also fixes the composite
map to the auxiliary source reflex base. -/
@[reassoc (attr := simp)]
theorem action_toHom_sourceBase
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    (E.action sigma).toHom ≫ E.sourceBase.baseMap =
      E.sourceBase.baseMap := by
  change (E.action sigma).toHom ≫
      (E.base.baseMap ≫ D.arithmeticBaseMap.baseMap) =
    E.base.baseMap ≫ D.arithmeticBaseMap.baseMap
  rw [← Category.assoc, FiniteLevel.AutOver.toHom_over]

/-- **The exact healthy-base-change input used before Galois descent in
Va3, Lemma 6.2.3.**

The finite Galois cover itself is independent of Vasiu's healthy-regular test
class, so this is deliberately a separate package.  Its two mathematical
clauses are precisely the ones used to carry the EP of the auxiliary source
model to the Galois extension: the generic-point square is cartesian, and
healthy regular tests behave under the actual composite source-base map.

For Vasiu's test class these are the base-change facts invoked in Va3
3.2.2(4) and 3.2.3.3.  Pinned Mathlib has no abelian schemes and therefore
cannot define that test class internally; the boundary is nevertheless
indexed by the actual finite Galois base, actual composite arithmetic map,
and actual source test class.  It contains no component, action, descent, or
target-model conclusion. -/
structure SourceExtensionData
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) where
  /-- Healthy regular test schemes over the finite Galois extension ring. -/
  testClass : ICMGeometry.HealthyRegularTestClass E.extensionRing
  /-- The generic square of the actual composite source extension is
  cartesian. -/
  sourceCartesian : ICMBaseChange.IsCartesian E.sourceBase
  /-- Healthy regular tests ascend and restrict along that actual source
  extension. -/
  sourceHealthyBaseChange : ICMBaseChange.HealthyRegularBaseChangeTheorem
    D.coverGenericShimuraVariety.testClass testClass E.sourceBase
  /-- The generic-point square for the finite Galois extension of the target
  reflex ring is cartesian. -/
  targetCartesian : ICMBaseChange.IsCartesian E.base
  /-- Healthy regular tests ascend and restrict along the finite etale target
  extension, as in Va3 3.2.2(4) and 3.2.3.3. -/
  targetHealthyBaseChange : ICMBaseChange.HealthyRegularBaseChangeTheorem
    D.targetGenericShimuraVariety.testClass testClass E.base
  /-- A healthy regular test scheme is flat over the DVR, so its generic
  fibre is dense.  The abstract test-class carrier deliberately forgets
  flatness; this clause records the exact topological consequence used when
  restricting an EP extension to an open-and-closed component. -/
  genericFibre_dense :
    ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme E.extensionRing),
      testClass.IsHealthyRegular fY →
        DenseRange (ICMGeometry.genericFibreProj fY).base
  /-- The generic Galois cover remains an actual fpqc torsor after every
  scalar extension.  This is the scheme-theoretic form of the finite Galois
  field extension used in Va3 6.2.3: its graph maps cover the double overlap,
  so invariant component morphisms satisfy the fpqc Cech relation. -/
  genericScalarExtensionTorsor :
    ∀ (X : Scheme.{0})
      (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing),
      FiniteGroupQuotient.IsGlobalFpqcTorsor
        (E.genericBaseChangeAction xK) ⊤
        (Limits.pullback.fst xK E.base.genericMap)
  /-- Healthy regularity is invariant under the Galois twist of the base (iteration 5): a twist
  is an automorphism of `Spec O_E`. -/
  healthy_twist : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme E.extensionRing) (σ : E.group),
      testClass.IsHealthyRegular fY →
        testClass.IsHealthyRegular (fY ≫ (E.action σ).toHom)
  /-- Healthy regularity passes to open-and-closed pieces (iteration 5): such a piece is a
  disjoint summand. -/
  healthy_of_clopen : ∀ {Y Y' : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme E.extensionRing) (i : Y' ⟶ Y) [IsOpenImmersion i],
      IsClosed (Set.range i.base) → testClass.IsHealthyRegular fY →
        testClass.IsHealthyRegular (i ≫ fY)

/-- **The base-changed source model has the extension property** (iteration 4, T2b): the
source model is the base change of the all-level cover `𝓜₁`, whose extension property is
legitimate, and the extension property survives the base change ([Va3, 3.2.3.3]). -/
theorem SourceExtensionData.sourceEP (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData) :
    ICMGeometry.HasExtensionProperty A.testClass
      (ICMBaseChange.baseChangeStruct E.sourceBase D.coverAllLevel.structureMorphism) :=
  ICMBaseChange.hasExtensionProperty_baseChange E.sourceBase A.sourceCartesian
    A.sourceHealthyBaseChange D.coverAllLevel.extensionProperty

/-- Every scalar extension along Va3's generic Galois cover is therefore the
actual categorical quotient by the displayed Galois action.  This is the
precise universal property used below to descend the component comparison. -/
theorem SourceExtensionData.genericScalarExtension_isQuotient
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData) (X : Scheme.{0})
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing) :
    FiniteLevel.IsFiniteLevelQuotient
      (E.genericBaseChangeAction xK) ⊤
      (Limits.pullback.fst xK E.base.genericMap) :=
  FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor X xK)

/-- The actual source integral model after extension to the finite Galois
base. -/
noncomputable def sourceModel
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    IntegralModelScheme E.extensionRing where
  carrier := ICMBaseChange.baseChangeModel E.sourceBase
    D.coverAllLevel.structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct E.sourceBase
    D.coverAllLevel.structureMorphism

/-- **The chosen finite Galois factor inside the common strict
henselization.**

In Va3, Lemma 6.2.3 the finite etale Galois reflex extension used for
effective descent is viewed inside the common strict henselization
`O_(v₂)^sh = O_(v₁)^sh`.  Strict henselianity gives such a factor only
after choosing the relevant local factor.  This structure records that
smallest missing actual object: an actual arithmetic-base map from the
finite Galois ring to the common strict henselization and the two literal
triangle equations.  It contains no connected component, comparison
isomorphism, open locus, normalization, EP, or ICM conclusion. -/
structure StrictHenselizationFactorization
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (Sh : Va3CommonStrictHenselization D) where
  toStrict : ICMBaseChange.ArithmeticBaseMap E.extensionRing Sh.carrier
  base_triangle : toStrict.baseMap ≫ E.base.baseMap = Sh.targetBase.baseMap
  generic_triangle :
    toStrict.genericMap ≫ E.base.genericMap = Sh.targetBase.genericMap

namespace StrictHenselizationFactorization

/-- The chosen factorization also identifies the two composite source-base
maps from the common strict henselization to `O_(v₁)`. -/
theorem sourceBase_baseMap
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.toStrict.baseMap ≫ E.sourceBase.baseMap = Sh.sourceBase.baseMap := by
  change F.toStrict.baseMap ≫
      (E.base.baseMap ≫ D.arithmeticBaseMap.baseMap) =
    Sh.targetBase.baseMap ≫ D.arithmeticBaseMap.baseMap
  rw [← Category.assoc, F.base_triangle]

/-- The analogous equality holds on the fraction-field bases. -/
theorem sourceBase_genericMap
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.toStrict.genericMap ≫ E.sourceBase.genericMap =
      Sh.sourceBase.genericMap := by
  change F.toStrict.genericMap ≫
      (E.base.genericMap ≫ D.arithmeticBaseMap.genericMap) =
    Sh.targetBase.genericMap ≫ D.arithmeticBaseMap.genericMap
  rw [← Category.assoc, F.generic_triangle]

/-- The finite-Galois source model after the chosen further scalar extension
to the common strict henselization. -/
noncomputable def sourceModelOverStrict
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    IntegralModelScheme Sh.carrier where
  carrier := ICMBaseChange.baseChangeModel F.toStrict
    E.sourceModel.structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct F.toStrict
    E.sourceModel.structureMorphism

/-- Iterated base change through the chosen finite Galois factor is
canonically the direct base change to the common strict henselization.  This
is a pullback-pasting theorem about the actual source model, not a component
comparison input. -/
noncomputable def sourceModelIso
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.sourceModelOverStrict.carrier ≅ Sh.sourceModel.carrier := by
  have hIter : IsPullback
      (ICMBaseChange.baseChangeProj F.toStrict
          E.sourceModel.structureMorphism ≫
        ICMBaseChange.baseChangeProj E.sourceBase
          D.coverAllLevel.structureMorphism)
      (F.sourceModelOverStrict.structureMorphism)
      D.coverAllLevel.structureMorphism Sh.sourceBase.baseMap := by
    rw [← F.sourceBase_baseMap]
    exact (IsPullback.of_hasPullback
      E.sourceModel.structureMorphism F.toStrict.baseMap).paste_horiz
        (IsPullback.of_hasPullback
          D.coverAllLevel.structureMorphism E.sourceBase.baseMap)
  exact hIter.isoIsPullback _ _
    (IsPullback.of_hasPullback
      D.coverAllLevel.structureMorphism Sh.sourceBase.baseMap)

@[reassoc (attr := simp)]
theorem sourceModelIso_hom_proj
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.sourceModelIso.hom ≫
        ICMBaseChange.baseChangeProj Sh.sourceBase
          D.coverAllLevel.structureMorphism =
      ICMBaseChange.baseChangeProj F.toStrict
          E.sourceModel.structureMorphism ≫
        ICMBaseChange.baseChangeProj E.sourceBase
          D.coverAllLevel.structureMorphism := by
  exact IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)]
theorem sourceModelIso_hom_struct
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.sourceModelIso.hom ≫ Sh.sourceModel.structureMorphism =
      F.sourceModelOverStrict.structureMorphism := by
  exact IsPullback.isoIsPullback_hom_snd _ _ _ _

end StrictHenselizationFactorization

/-- The full scalar extension of the Hodge-cover model maps to its intermediate
base change over the target reflex prime.  This is the morphism in the left
square of the pullback-pasting diagram for the tower
`O_(v) → O_(v₂) → O_E`. -/
noncomputable def sourceModelToCoverModelOverTargetPrime
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.sourceModel.carrier ⟶ D.coverAllLevelOverTargetPrime.carrier :=
  Limits.pullback.lift
    (ICMBaseChange.baseChangeProj E.sourceBase
      D.coverAllLevel.structureMorphism)
    (E.sourceModel.structureMorphism ≫ E.base.baseMap)
    (by
      erw [ICMBaseChange.baseChange_condition]
      rfl)

@[reassoc (attr := simp)]
theorem sourceModelToCoverModelOverTargetPrime_proj
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.sourceModelToCoverModelOverTargetPrime ≫
        Limits.pullback.fst D.coverAllLevel.structureMorphism
          D.arithmeticBaseMap.baseMap =
      ICMBaseChange.baseChangeProj E.sourceBase
        D.coverAllLevel.structureMorphism := by
  exact Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sourceModelToCoverModelOverTargetPrime_struct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.sourceModelToCoverModelOverTargetPrime ≫
        D.coverAllLevelOverTargetPrime.structureMorphism =
      E.sourceModel.structureMorphism ≫ E.base.baseMap := by
  exact Limits.pullback.lift_snd _ _ _

/-- The full source-model map is the pullback of the finite Galois arithmetic
map `Spec O_E → Spec O_(v₂)`.  This is the left-hand pullback square obtained
by cancelling the target-prime square from the outer composite square. -/
theorem sourceModelToCoverModelOverTargetPrime_isPullback
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    IsPullback E.sourceModelToCoverModelOverTargetPrime
      E.sourceModel.structureMorphism
      D.coverAllLevelOverTargetPrime.structureMorphism E.base.baseMap := by
  have houter : IsPullback
      (E.sourceModelToCoverModelOverTargetPrime ≫
        Limits.pullback.fst D.coverAllLevel.structureMorphism
          D.arithmeticBaseMap.baseMap)
      E.sourceModel.structureMorphism D.coverAllLevel.structureMorphism
      (E.base.baseMap ≫ D.arithmeticBaseMap.baseMap) := by
    rw [E.sourceModelToCoverModelOverTargetPrime_proj]
    change IsPullback
      (Limits.pullback.fst D.coverAllLevel.structureMorphism E.sourceBase.baseMap)
      (Limits.pullback.snd D.coverAllLevel.structureMorphism E.sourceBase.baseMap)
      D.coverAllLevel.structureMorphism E.sourceBase.baseMap
    exact IsPullback.of_hasPullback D.coverAllLevel.structureMorphism
      E.sourceBase.baseMap
  have hright : IsPullback
      (Limits.pullback.fst D.coverAllLevel.structureMorphism
        D.arithmeticBaseMap.baseMap)
      D.coverAllLevelOverTargetPrime.structureMorphism
      D.coverAllLevel.structureMorphism D.arithmeticBaseMap.baseMap := by
    change IsPullback
      (Limits.pullback.fst D.coverAllLevel.structureMorphism
        D.arithmeticBaseMap.baseMap)
      (Limits.pullback.snd D.coverAllLevel.structureMorphism
        D.arithmeticBaseMap.baseMap)
      D.coverAllLevel.structureMorphism D.arithmeticBaseMap.baseMap
    exact IsPullback.of_hasPullback D.coverAllLevel.structureMorphism
      D.arithmeticBaseMap.baseMap
  exact IsPullback.of_right houter
    E.sourceModelToCoverModelOverTargetPrime_struct hright

/-- The full scalar-extension map is integral: it is the base change of the
finite Galois base morphism. -/
theorem sourceModelToCoverModelOverTargetPrime_integral
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    IsIntegralHom E.sourceModelToCoverModelOverTargetPrime := by
  exact MorphismProperty.of_isPullback (P := @IsIntegralHom)
    E.sourceModelToCoverModelOverTargetPrime_isPullback.flip
      (inferInstance : IsIntegralHom E.base.baseMap)

/-- The canonical automorphism of the scalar-extended source model induced
by one element of Va3's finite Galois group.  It fixes the projection to the
unextended source model and acts on the extension-base coordinate. -/
noncomputable def sourceModelBaseChangeAut
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    FiniteLevel.AutOver
      (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap) := by
  let a := E.action sigma
  let aInv := E.action sigma⁻¹
  let e : E.sourceModel.carrier ≅ E.sourceModel.carrier :=
    { hom := Limits.pullback.lift
        (Limits.pullback.fst D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
        (Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap ≫ a.toHom) (by
          rw [Category.assoc, E.action_toHom_sourceBase]
          exact Limits.pullback.condition)
      inv := Limits.pullback.lift
        (Limits.pullback.fst D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
        (Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap ≫ aInv.toHom) (by
          rw [Category.assoc, E.action_toHom_sourceBase]
          exact Limits.pullback.condition)
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · simp
        · simp [a, aInv]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · simp
        · simp [a, aInv] }
  -- Mathlib Dec 2026: `Aut` is a structure around the isomorphism.
  exact Aut.of <| Over.isoMk (f := Over.mk (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap)) (g := Over.mk (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap)) e (by
    change e.hom ≫
        Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap ≫ E.sourceBase.baseMap =
      Limits.pullback.snd D.coverAllLevel.structureMorphism
        E.sourceBase.baseMap ≫ E.sourceBase.baseMap
    simp [e, a, sourceBase, ICMBaseChange.ArithmeticBaseMap.comp,
      Category.assoc])

@[simp]
theorem sourceModelBaseChangeAut_toHom
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    (E.sourceModelBaseChangeAut sigma).toHom =
      Limits.pullback.lift
        (Limits.pullback.fst D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
        (Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap ≫ (E.action sigma).toHom) (by
          rw [Category.assoc, E.action_toHom_sourceBase]
          exact Limits.pullback.condition) := by
  rfl

/-- The canonical scalar-extension automorphisms form an actual Galois
action.  Its group law is inherited from the already carried action on the
finite Galois arithmetic base. -/
noncomputable def sourceModelBaseChangeAction
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    FiniteLevel.HeckeAction E.group
      (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap) where
  toFun := E.sourceModelBaseChangeAut
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    apply Limits.pullback.hom_ext
    · change (E.sourceModelBaseChangeAut 1).toHom ≫
          Limits.pullback.fst D.coverAllLevel.structureMorphism
            E.sourceBase.baseMap =
        (1 : FiniteLevel.AutOver
          (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap)).toHom ≫
          Limits.pullback.fst D.coverAllLevel.structureMorphism
            E.sourceBase.baseMap
      simp [sourceModelBaseChangeAut_toHom]
      exact Category.id_comp
        (Limits.pullback.fst D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
    · change (E.sourceModelBaseChangeAut 1).toHom ≫
          Limits.pullback.snd D.coverAllLevel.structureMorphism
            E.sourceBase.baseMap =
        (1 : FiniteLevel.AutOver
          (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap)).toHom ≫
          Limits.pullback.snd D.coverAllLevel.structureMorphism
            E.sourceBase.baseMap
      simp [sourceModelBaseChangeAut_toHom]
      exact Category.id_comp
        (Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
  map_mul' sigma tau := by
    apply FiniteLevel.AutOver.toHom_injective
    apply Limits.pullback.hom_ext
    · change _ ≫ Limits.pullback.fst _ _ = _
      simp
    · change _ ≫ Limits.pullback.snd _ _ = _
      simp

/-- The canonical Galois action fixes the actual projection from the scalar
extension back to the original source model. -/
@[reassoc (attr := simp)]
theorem sourceModelBaseChangeAction_toHom_proj
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    (E.sourceModelBaseChangeAction sigma).toHom ≫
        ICMBaseChange.baseChangeProj E.sourceBase
          D.coverAllLevel.structureMorphism =
      ICMBaseChange.baseChangeProj E.sourceBase
        D.coverAllLevel.structureMorphism := by
  change _ ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _
  simp [sourceModelBaseChangeAction]

/-- On the extension-base coordinate, the canonical action is exactly the
displayed Galois action. -/
@[reassoc (attr := simp)]
theorem sourceModelBaseChangeAction_toHom_struct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    (E.sourceModelBaseChangeAction sigma).toHom ≫
        E.sourceModel.structureMorphism =
      E.sourceModel.structureMorphism ≫ (E.action sigma).toHom := by
  change _ ≫ Limits.pullback.snd _ _ =
    Limits.pullback.snd _ _ ≫ (E.action sigma).toHom
  simp [sourceModelBaseChangeAction]

/-- The actual constructed target normalization after extension to the same
finite Galois base.  This object will be used by the subsequent generic-
component comparison, but is not part of the effectivity theorem below. -/
noncomputable def targetModel
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) : IntegralModelScheme E.extensionRing where
  carrier := ICMBaseChange.baseChangeModel E.base
    (D.targetNormalizationModel g).structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct E.base
    (D.targetNormalizationModel g).structureMorphism

/-- **The source model is a healthy regular test scheme** over the finite Galois base: the
base change of the healthy regular all-level cover `𝓜₁` (iteration 4, T2b; formerly smoothness
of the base change of the finite level `M₁`). -/
theorem sourceModel_healthy
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (A : E.SourceExtensionData) :
    A.testClass.IsHealthyRegular E.sourceModel.structureMorphism :=
  A.sourceHealthyBaseChange.ascend _ D.coverAllLevel_healthy

/-- **The source model is flat** over the finite Galois base: base change of `𝓜₁ ⟶ Spec O_(v)`,
which is a pro-étale cover of the smooth finite level followed by its structure morphism. -/
theorem sourceModel_flat
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    Flat E.sourceModel.structureMorphism := by
  haveI : Flat D.coverModel.structureMorphism := by
    haveI := D.coverModel_isSmoothIntegralModel.smooth
    infer_instance
  haveI : Flat D.coverAllLevel.structureMorphism := D.coverAllLevel.flat
  change Flat (Limits.pullback.snd D.coverAllLevel.structureMorphism E.sourceBase.baseMap)
  infer_instance

/-- The auxiliary integral model retains its actual extension property after
passage to Va3's finite Galois base.  This is the deduction made immediately
before the words "we have a natural Galois-descent datum" in the proof of
Va3, Lemma 6.2.3.  Since iteration 4 it is the explicit component-step input
`SourceExtensionData.sourceEP` (the old derivation from `M₁`'s finite-level EP is
`sourceEP_of_coverEP`). -/
theorem sourceModel_extensionProperty
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData) :
    ICMGeometry.HasExtensionProperty A.testClass
      E.sourceModel.structureMorphism := by
  change ICMGeometry.HasExtensionProperty A.testClass
    (ICMBaseChange.baseChangeStruct E.sourceBase
      D.coverAllLevel.structureMorphism)
  exact A.sourceEP

/-- The structure morphism of a selected source component over Va3's finite
Galois extension ring. -/
noncomputable abbrev sourceComponentStructure
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) :
    C.carrier ⟶ ICMGeometry.baseScheme E.extensionRing :=
  C.inclusion ≫ E.sourceModel.structureMorphism

/-- The same component with its extension-base structure twisted by a Galois
element.  A semilinear automorphism with multiplier `σ` is exactly an
ordinary morphism from this twisted source to the untwisted source model. -/
noncomputable def twistedSourceComponentStructure
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    C.carrier ⟶ ICMGeometry.baseScheme E.extensionRing :=
  E.sourceComponentStructure C ≫ (E.action σ).toHom

/-- **A selected component of the source model is a healthy regular test scheme**: it is an
open-and-closed piece of the healthy regular source model (iteration 5; formerly smoothness). -/
theorem sourceComponent_healthy
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (A : E.SourceExtensionData)
    (C : SchemeConnectedComponent E.sourceModel.carrier) :
    A.testClass.IsHealthyRegular (E.sourceComponentStructure C) :=
  A.healthy_of_clopen _ C.inclusion C.range_isClopen.1 (E.sourceModel_healthy A)

/-- The Galois twist of a selected component is again a healthy regular test scheme. -/
theorem twistedSourceComponent_healthy
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (A : E.SourceExtensionData)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    A.testClass.IsHealthyRegular (E.twistedSourceComponentStructure C σ) :=
  A.healthy_twist _ σ (E.sourceComponent_healthy A C)

/-- The Galois twist of a selected component is flat over the Galois base. -/
theorem twistedSourceComponent_flat
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    Flat (E.twistedSourceComponentStructure C σ) := by
  haveI := E.sourceModel_flat
  letI : IsIso (E.action σ).toHom := by
    change IsIso (FiniteLevel.AutOver.toIso (E.action σ)).hom
    infer_instance
  change Flat ((C.inclusion ≫ E.sourceModel.structureMorphism) ≫ (E.action σ).toHom)
  infer_instance

/-- A nonempty connected component over the integral Galois base meets its generic fibre, also
after a Galois twist.  The twisted component is flat, and flat morphisms lift generizations, so
the generic point of the irreducible base is in its image (iteration 5: flatness replaces
smoothness). -/
theorem twistedSourceComponent_genericFibre_nonempty
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    Nonempty (ICMGeometry.genericFibre
      (E.twistedSourceComponentStructure C σ)) := by
  let f := E.twistedSourceComponentStructure C σ
  haveI : Flat f := E.twistedSourceComponent_flat C σ
  letI : IrreducibleSpace (ICMGeometry.baseScheme E.extensionRing) := by
    change IrreducibleSpace (PrimeSpectrum E.extensionRing)
    infer_instance
  have hgeneric : genericPoint (ICMGeometry.baseScheme E.extensionRing) ∈
      Set.range f.base := by
    obtain ⟨x, -, hx⟩ := (Flat.generalizingMap f)
      (genericPoint_specializes (f.base C.point))
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hgeneric
  let y : ICMGeometry.genericBase E.extensionRing :=
    (⊥ : PrimeSpectrum (FractionRing E.extensionRing))
  have hgp : genericPoint (ICMGeometry.baseScheme E.extensionRing) =
      (⊥ : PrimeSpectrum E.extensionRing) := by
    change genericPoint (Spec (CommRingCat.of E.extensionRing)) = _
    exact AlgebraicGeometry.genericPoint_eq_bot_of_affine _
  have hxy : f x = ICMGeometry.genericInclusion E.extensionRing y := by
    rw [genericInclusion_apply_eq_genericPoint]
    exact hx.trans hgp
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  exact ⟨z⟩

/-- The generic fibre of a Galois-twisted component is canonically the
ordinary generic fibre with its fraction-field coordinate untwisted.  This is
an actual pullback isomorphism, built from the compatibility of the integral
and generic Galois actions. -/
noncomputable def twistedGenericFibreIso
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    ICMGeometry.genericFibre (E.twistedSourceComponentStructure C σ) ≅
      ICMGeometry.genericFibre (E.sourceComponentStructure C) where
  hom := Limits.pullback.lift
    (ICMGeometry.genericFibreProj (E.twistedSourceComponentStructure C σ))
    (ICMGeometry.genericFibreStruct
        (E.twistedSourceComponentStructure C σ) ≫
      (E.genericAction σ⁻¹).toHom)
    (by
      rw [Category.assoc, E.genericAction_compatible]
      simp only [← Category.assoc]
      rw [← ICMGeometry.genericFibre_condition
        (E.twistedSourceComponentStructure C σ)]
      simp [twistedSourceComponentStructure])
  inv := Limits.pullback.lift
    (ICMGeometry.genericFibreProj (E.sourceComponentStructure C))
    (ICMGeometry.genericFibreStruct (E.sourceComponentStructure C) ≫
      (E.genericAction σ).toHom)
    (by
      rw [Category.assoc, E.genericAction_compatible]
      rw [← Category.assoc,
        ← ICMGeometry.genericFibre_condition (E.sourceComponentStructure C)]
      rfl)
  hom_inv_id := by
    apply ICMGeometry.genericFibre_hom_ext
    · simp [ICMGeometry.genericFibreProj]
    · simp [ICMGeometry.genericFibreStruct]
  inv_hom_id := by
    apply ICMGeometry.genericFibre_hom_ext
    · simp [ICMGeometry.genericFibreProj]
    · simp [ICMGeometry.genericFibreStruct]

@[reassoc (attr := simp)]
theorem twistedGenericFibreIso_hom_struct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    (E.twistedGenericFibreIso C σ).hom ≫
        ICMGeometry.genericFibreStruct (E.sourceComponentStructure C) =
      ICMGeometry.genericFibreStruct
          (E.twistedSourceComponentStructure C σ) ≫
        (E.genericAction σ⁻¹).toHom := by
  simp [twistedGenericFibreIso, ICMGeometry.genericFibreStruct]

@[reassoc (attr := simp)]
theorem twistedGenericFibreIso_hom_proj
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    (E.twistedGenericFibreIso C σ).hom ≫
        ICMGeometry.genericFibreProj (E.sourceComponentStructure C) =
      ICMGeometry.genericFibreProj
        (E.twistedSourceComponentStructure C σ) := by
  simp [twistedGenericFibreIso, ICMGeometry.genericFibreProj]

@[reassoc (attr := simp)]
theorem twistedGenericFibreIso_inv_struct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    (E.twistedGenericFibreIso C σ).inv ≫
        ICMGeometry.genericFibreStruct
          (E.twistedSourceComponentStructure C σ) =
      ICMGeometry.genericFibreStruct (E.sourceComponentStructure C) ≫
        (E.genericAction σ).toHom := by
  simp [twistedGenericFibreIso, ICMGeometry.genericFibreStruct]

@[reassoc (attr := simp)]
theorem twistedGenericFibreIso_inv_proj
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    (E.twistedGenericFibreIso C σ).inv ≫
        ICMGeometry.genericFibreProj
          (E.twistedSourceComponentStructure C σ) =
      ICMGeometry.genericFibreProj (E.sourceComponentStructure C) := by
  simp [twistedGenericFibreIso, ICMGeometry.genericFibreProj]

/-- **EP extends each generic semilinear Galois map, uniquely.**

For a selected component and `σ` in the actual Galois group, any actual
generic-fibre morphism from the `σ`-twist into the auxiliary source model,
over the extension fraction field, extends uniquely to an actual morphism of
integral schemes.  Its displayed base equation is precisely semilinearity.

This is the Lean proof of the extension-property deduction in Va3, Lemma
6.2.3.  It does not assume or conclude the group law, preservation of the
selected component, Mumford's affine-orbit hypothesis, or effective descent;
those are the next source steps. -/
theorem extendGenericSemilinearMap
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
      ICMGeometry.genericFibreMap f.1 f.2 = u := by
  exact E.sourceModel_extensionProperty A
    (E.twistedSourceComponentStructure C σ)
    (E.twistedSourceComponent_healthy A C σ) u hu

/-- The target generic Shimura variety after extension to the fraction field
of Va3's finite Galois base. -/
noncomputable def targetGenericOverExtension
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) : Scheme.{0} :=
  Limits.pullback D.targetGenericShimuraVariety.structureMorphism
    E.base.genericMap

/-- The scalar extension of the auxiliary cover generic Shimura variety to
the target reflex field, and then to Va3's finite Galois field. -/
noncomputable def coverGenericOverExtension
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) : Scheme.{0} :=
  Limits.pullback
    (Limits.pullback.snd
      D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
      D.targetToCoverFiniteMap.genericBaseMap)
    E.base.genericMap

/-- The actual base change to the finite Galois field of the generic Shimura
morphism induced by Va3's finite target-to-cover map. -/
noncomputable def genericComparisonOverExtension
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.targetGenericOverExtension ⟶ E.coverGenericOverExtension :=
  Limits.pullback.lift
    (Limits.pullback.fst D.targetGenericShimuraVariety.structureMorphism
        E.base.genericMap ≫
      D.targetToCoverGenericFunctoriality.hom)
    (Limits.pullback.snd D.targetGenericShimuraVariety.structureMorphism
      E.base.genericMap)
    (by
      rw [Category.assoc, D.targetToCoverGenericFunctoriality.commutes]
      exact Limits.pullback.condition)

/-- The structure morphism of the base-changed target generic Shimura
variety over the finite Galois fraction field. -/
noncomputable abbrev targetGenericOverExtensionStruct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.targetGenericOverExtension ⟶ ICMGeometry.genericBase E.extensionRing :=
  Limits.pullback.snd D.targetGenericShimuraVariety.structureMorphism
    E.base.genericMap

/-- The structure morphism of the twice-base-changed auxiliary cover generic
Shimura variety over the same finite Galois fraction field. -/
noncomputable abbrev coverGenericOverExtensionStruct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.coverGenericOverExtension ⟶ ICMGeometry.genericBase E.extensionRing :=
  Limits.pullback.snd
    (Limits.pullback.snd
      D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
      D.targetToCoverFiniteMap.genericBaseMap)
    E.base.genericMap

/-- The scalar extension of a genuine target generic connected component to
Va3's finite Galois field. -/
noncomputable def targetComponentOverExtension
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier) :
    Scheme.{0} :=
  Limits.pullback
    (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
    E.base.genericMap

/-- The scalar-extended component maps canonically into the scalar-extended
target Shimura variety. -/
noncomputable def targetComponentOverExtensionMap
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier) :
    E.targetComponentOverExtension C ⟶ E.targetGenericOverExtension :=
  Limits.pullback.lift
    (Limits.pullback.fst
        (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap ≫ C.inclusion)
    (Limits.pullback.snd
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
      E.base.genericMap)
    (by
      simpa only [Category.assoc] using!
        (Limits.pullback.condition :
          Limits.pullback.fst
              (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
              E.base.genericMap ≫
                (C.inclusion ≫
                  D.targetGenericShimuraVariety.structureMorphism) =
            Limits.pullback.snd
              (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
              E.base.genericMap ≫ E.base.genericMap))

@[reassoc (attr := simp)]
theorem targetComponentOverExtensionMap_fst
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier) :
    E.targetComponentOverExtensionMap C ≫
        Limits.pullback.fst
          D.targetGenericShimuraVariety.structureMorphism E.base.genericMap =
      Limits.pullback.fst
          (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
          E.base.genericMap ≫ C.inclusion := by
  simp [targetComponentOverExtensionMap]

@[reassoc (attr := simp)]
theorem targetComponentOverExtensionMap_snd
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier) :
    E.targetComponentOverExtensionMap C ≫ E.targetGenericOverExtensionStruct =
      Limits.pullback.snd
        (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap := by
  simp [targetComponentOverExtensionMap]

/-- The actual finite Shimura comparison remains a morphism over the finite
Galois fraction field. -/
theorem genericComparisonOverExtension_commutes
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.genericComparisonOverExtension ≫ E.coverGenericOverExtensionStruct =
      E.targetGenericOverExtensionStruct := by
  simp [genericComparisonOverExtension]

end Va3FiniteGaloisBase

end VasiuICM
