import RequestProject.Conditional.CorrectedPreabelianTransferSourceData
import RequestProject.Verified.GeometricallyConnectedComponents
import RequestProject.Verified.ConnectedComponentIrreducible

/-!
# Va3 6.2.3's geometric-connectedness clause from geometric connectedness over the generic base

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.  This
  repository carries the clause as the field
  `VasiuICM.Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up` (*Tame going-up criterion*): the same mechanism, in the
  form *"a connected component of a smooth special fibre over an algebraically
  closed field is irreducible"*, i.e. a selected component stays connected after
  every field extension of the base.

This module discharges that clause from a *single* input: geometric
connectedness of the selected cover component over the generic base
`Spec Frac(O)`, before the passage to Va3's comparison base `K₀`.  The two
ingredients are proved without any Shimura-specific input in
`RequestProject/Verified/GeometricallyConnectedComponents.lean`:

* geometric connectedness is stable under base change, so the `K₀`-base change
  of the component is geometrically connected over `K₀`;
* a geometrically connected scheme over a field is connected, hence coincides
  with each of its connected components, so every connected component of the
  base change is again geometrically connected over `K₀`.
-/

namespace VasiuICM

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

/-- **Va3 6.2.3's geometric-connectedness clause at `K₀`, from geometric
connectedness over the generic base.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712), carried in this repository by the field
`Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`;
equivalently, the component step in the proof of `prop:tame-going-up` (§8.1 of
`Vasiu_integral_models_streamlined.tex`).

Formally: let `f : X ⟶ Spec Frac(O)` be geometrically connected — this is the
selected cover component over the generic base — and let `Kb` be Va3's
comparison base `K₀`.  Then every represented connected component `Z` of the
`K₀`-base change `X ×_{Frac(O)} K₀` is geometrically connected over `K₀`. -/
theorem geometricallyConnected_component_pullbackAlong
    {O : Type} [CommRing O] (Kb : Va3GeometricComparisonBase O)
    {X : Scheme.{0}} (f : X ⟶ ICMGeometry.genericBase O)
    (hf : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z) f)
    (Z : SchemeConnectedComponent (Kb.pullbackAlong f)) :
    geometrically (fun W : Scheme.{0} => ConnectedSpace W)
      (Z.inclusion ≫ Kb.structMap f) :=
  geometrically_connectedSpace_component_of_pullback (K := Kb.K0) f Kb.toGenericBase hf
    Z.inclusion Z.point Z.range_eq_connectedComponent

/-- **The clause holds in the exact shape required by
`Va3GenericComponentComparison`.**

Informal source: same as `geometricallyConnected_component_pullbackAlong`; this
restatement is literally the type of the structure field
`Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`
(Va3 Lemma 6.2.3, line 4712), so it can be used directly when building that
structure, given geometric connectedness of the selected cover component over
the generic base. -/
theorem coverComponentOverK0_geometricallyConnected_of_geometricallyConnected
    {O : Type} [CommRing O] (Kb : Va3GeometricComparisonBase O)
    {X : Scheme.{0}} (f : X ⟶ ICMGeometry.genericBase O)
    (hf : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z) f) :
    ∀ Z : SchemeConnectedComponent (Kb.pullbackAlong f),
      geometrically (fun W : Scheme.{0} => ConnectedSpace W)
        (Z.inclusion ≫ Kb.structMap f) :=
  fun Z => geometricallyConnected_component_pullbackAlong Kb f hf Z

/-- **A represented connected component of a locally integral scheme is
irreducible.**

Informal source: the sentence "a connected component of a smooth special fibre
over an algebraically closed field is irreducible" in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`), stated
for the represented components `SchemeConnectedComponent` used throughout this
development.

The carrier of a represented component is homeomorphic onto its range, which is
a topological connected component, and the latter is irreducible by
`isIrreducible_connectedComponent_of_stalk_isDomain`. -/
theorem SchemeConnectedComponent.irreducibleSpace_carrier {X : Scheme.{0}}
    [IsLocallyNoetherian X] (h : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (C : SchemeConnectedComponent X) : IrreducibleSpace C.carrier := by
  have hrange : IsIrreducible (Set.range C.inclusion.base) := by
    rw [C.range_eq_connectedComponent]
    exact isIrreducible_connectedComponent_of_stalk_isDomain X h _
  have hpre : IsPreirreducible (C.inclusion.base ⁻¹' (Set.range C.inclusion.base)) :=
    hrange.2.preimage C.inclusion.isOpenEmbedding
  exact { toNonempty := ⟨C.point⟩, isPreirreducible_univ := by simpa using! hpre }

/-- **Transport of a represented connected component along an isomorphism.**

Informal source: the last step of the component comparison in Va3 Lemma 6.2.3,
in the case where the base-changed finite Shimura morphism is an isomorphism:
the selected component on the target side is then carried to a genuine
connected component on the cover side.

The carrier is unchanged and the inclusion is composed with the isomorphism;
the range condition holds because a homeomorphism maps a connected component
onto the connected component of the image point. -/
noncomputable def SchemeConnectedComponent.transport {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
    (C : SchemeConnectedComponent X) : SchemeConnectedComponent Y where
  carrier := C.carrier
  inclusion := C.inclusion ≫ f
  point := C.point
  range_eq_connectedComponent := by
    have hcomp : Set.range (C.inclusion ≫ f).base
        = f.base '' Set.range C.inclusion.base := by
      simp [Set.range_comp]
    have himg : f.homeomorph '' connectedComponent (C.inclusion.base C.point)
        = connectedComponent (f.homeomorph (C.inclusion.base C.point)) := by
      have := (f.homeomorph).image_connectedComponentIn (s := Set.univ)
        (x := C.inclusion.base C.point) (Set.mem_univ _)
      simpa [connectedComponentIn_univ, Set.image_univ, (f.homeomorph).surjective.range_eq]
        using this
    rw [hcomp, C.range_eq_connectedComponent]
    exact himg

/-- **A component comparison along an isomorphism.**

Informal source: the `comparison` clause of
`Va3GenericComponentComparison` (Va3 Lemma 6.2.3) in the case where the
base-changed finite Shimura morphism is an isomorphism: the identified
components are then the given one and its transport. -/
noncomputable def SchemeConnectedComponentIsoAlong.ofIsIso {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsIso f] (C : SchemeConnectedComponent X) :
    SchemeConnectedComponentIsoAlong f C (C.transport f) where
  iso := Iso.refl _
  commutes := by simp [SchemeConnectedComponent.transport]

section ExtendedTargetComponent

universe v

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}

/-- **The scalar extension to Va3's finite Galois base of a geometrically
connected target component is connected.**

Informal source: the sentence of Va3 Lemma 6.2.3 in which the chosen component
`C` of the target Shimura variety is extended to the finite Galois field, and
the extension is *still one component*; equivalently the step of the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`) at which
the selected component of the fibre is not broken up by the base extension. -/
theorem connectedSpace_targetComponentOverExtension
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)) :
    ConnectedSpace (E.targetComponentOverExtension C) :=
  connectedSpace_of_geometricallyConnected (K := FractionRing E.extensionRing)
    (geometrically_connectedSpace_pullback_snd
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
      E.base.genericMap hC)

/-- **The scalar extension of a geometrically connected target component is an
honest connected component of the scalar-extended target Shimura variety.**

Informal source: the clause of Va3 Lemma 6.2.3 recorded in this repository as
the field `Va3GenericComponentComparison.targetComponent` together with
`targetComponentBaseChangeIso`: over the finite Galois base one selects a
connected component of the extended target Shimura variety which *is* the
scalar extension of the chosen component `C`.

This definition constructs that component: the carrier is literally the scalar
extension `E.targetComponentOverExtension C`, whose canonical map into the
extended target Shimura variety is an open and closed immersion (being the base
change of the open and closed immersion `C.inclusion`), and whose range is a
topological connected component because the scalar extension is connected. -/
noncomputable def extendedTargetComponent
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)) :
    SchemeConnectedComponent E.targetGenericOverExtension :=
  letI : ConnectedSpace (E.targetComponentOverExtension C) :=
    connectedSpace_targetComponentOverExtension E C hC
  letI : IsOpenImmersion (E.targetComponentOverExtensionMap C) :=
    isOpenImmersion_pullbackLift_comp C.inclusion
      D.targetGenericShimuraVariety.structureMorphism E.base.genericMap
  letI : IsClosedImmersion (E.targetComponentOverExtensionMap C) :=
    isClosedImmersion_pullbackLift_comp C.inclusion
      D.targetGenericShimuraVariety.structureMorphism E.base.genericMap
  { carrier := E.targetComponentOverExtension C
    inclusion := E.targetComponentOverExtensionMap C
    point := Classical.choice (inferInstance : Nonempty (E.targetComponentOverExtension C))
    range_eq_connectedComponent :=
      range_eq_connectedComponent_of_clopen_immersion (E.targetComponentOverExtensionMap C) _ }

@[simp]
theorem extendedTargetComponent_inclusion
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)) :
    (extendedTargetComponent E C hC).inclusion = E.targetComponentOverExtensionMap C :=
  rfl

/-- **Va3 6.2.3's base-change clause for the selected target component.**

Informal source: the two fields
`Va3GenericComponentComparison.targetComponentBaseChangeIso` and
`Va3GenericComponentComparison.targetComponentBaseChangeIso_commutes`, i.e. the
assertion of Va3 Lemma 6.2.3 that the component selected over the finite Galois
field is the scalar extension of the component `C` chosen over the target reflex
field, compatibly with the canonical map into the extended ambient Shimura
variety.

Both are here *proved* from a single geometric input: geometric connectedness of
`C` over the target reflex field.  The witnessing component is
`extendedTargetComponent`, and the isomorphism is the identity. -/
theorem exists_targetComponentBaseChangeIso
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)) :
    ∃ (Tc : SchemeConnectedComponent E.targetGenericOverExtension)
      (e : E.targetComponentOverExtension C ≅ Tc.carrier),
      e.hom ≫ Tc.inclusion = E.targetComponentOverExtensionMap C :=
  ⟨extendedTargetComponent E C hC, Iso.refl _, by simp⟩

/-- **A generic component comparison built from geometric connectedness.**

Informal source: Va3 Lemma 6.2.3, the paragraph in which the component `C` is
chosen over the target reflex field, extended to the finite Galois base, matched
with a component on the auxiliary Hodge-cover side, and finally compared over
the geometric base `K₀`; equivalently the component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`).

This smart constructor produces a full `Va3GenericComponentComparison` from
data in which the three purely topological clauses have been discharged: the
selected component over the Galois base, its identification with the scalar
extension of `C`, and the `K₀`-level geometric-connectedness clause are all
*derived* from geometric connectedness of the two chosen components over their
respective bases.  Only the genuinely Shimura-theoretic input remains: the
matching `comparison` of the extended target component with a component on the
cover side. -/
noncomputable def Va3GenericComponentComparison.ofGeometricallyConnected
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (targetComponentOverBase :
      SchemeConnectedComponent D.targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism))
    (coverComponent : SchemeConnectedComponent E.coverGenericOverExtension)
    (comparison : SchemeConnectedComponentIsoAlong E.genericComparisonOverExtension
      (extendedTargetComponent E targetComponentOverBase hC) coverComponent)
    (comparisonBase : Va3GeometricComparisonBase E.extensionRing)
    (hcover : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct)) :
    Va3GenericComponentComparison D E where
  targetComponentOverBase := targetComponentOverBase
  targetComponent := extendedTargetComponent E targetComponentOverBase hC
  coverComponent := coverComponent
  targetComponentBaseChangeIso := Iso.refl _
  targetComponentBaseChangeIso_commutes := by simp
  comparison := comparison
  comparisonBase := comparisonBase
  coverComponentOverK0_geometricallyConnected :=
    coverComponentOverK0_geometricallyConnected_of_geometricallyConnected comparisonBase
      (coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct) hcover

/-- **The cover-side component obtained by transport is geometrically connected.**

Informal source: the geometric-connectedness input on the cover side in Va3
Lemma 6.2.3, when the base-changed finite Shimura morphism is an isomorphism:
the transported component has the same structure morphism as the extended
target component, whose geometric connectedness comes from that of `C`. -/
theorem geometricallyConnected_transported_coverComponent
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism))
    [IsIso E.genericComparisonOverExtension] :
    geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (((extendedTargetComponent E C hC).transport
          E.genericComparisonOverExtension).inclusion ≫
        E.coverGenericOverExtensionStruct) := by
  have hstruct :
      ((extendedTargetComponent E C hC).transport
          E.genericComparisonOverExtension).inclusion ≫
        E.coverGenericOverExtensionStruct =
      Limits.pullback.snd
        (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap := by
    show (E.targetComponentOverExtensionMap C ≫ E.genericComparisonOverExtension) ≫
      E.coverGenericOverExtensionStruct = _
    rw [Category.assoc, E.genericComparisonOverExtension_commutes,
      E.targetComponentOverExtensionMap_snd]
  rw [hstruct]
  exact geometrically_connectedSpace_pullback_snd
    (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism) E.base.genericMap hC

/-- **The whole generic component comparison, when the base-changed Shimura
morphism is an isomorphism.**

Informal source: Va3 Lemma 6.2.3.  At an index where the base change to the
finite Galois field of the finite Shimura morphism is an isomorphism — for
instance where the auxiliary Hodge cover is the identity cover — the entire
component-comparison datum follows from a single geometric input: geometric
connectedness of the chosen component `C` over the target reflex field.  The
selected components, the base-change identification, the comparison and the
`K₀`-level geometric-connectedness clause are all constructed. -/
noncomputable def Va3GenericComponentComparison.ofGeometricallyConnectedOfIsIso
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism))
    (comparisonBase : Va3GeometricComparisonBase E.extensionRing)
    [IsIso E.genericComparisonOverExtension] :
    Va3GenericComponentComparison D E :=
  Va3GenericComponentComparison.ofGeometricallyConnected E C hC
    ((extendedTargetComponent E C hC).transport E.genericComparisonOverExtension)
    (SchemeConnectedComponentIsoAlong.ofIsIso E.genericComparisonOverExtension
      (extendedTargetComponent E C hC))
    comparisonBase
    (geometricallyConnected_transported_coverComponent E C hC)

end ExtendedTargetComponent

end

end VasiuICM
