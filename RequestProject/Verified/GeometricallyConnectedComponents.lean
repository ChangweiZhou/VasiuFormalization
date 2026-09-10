import Mathlib

/-!
# Connected components of a geometrically connected scheme over a field

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up` (*Tame going-up criterion*): the step *"a connected
  component of a smooth special fibre over an algebraically closed field is
  irreducible"*, i.e. the component selected there is not broken up after any
  extension of the base field, and the ramification locus argument may be run
  on the whole component.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the clause *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*,
  recorded in this repository as the field
  `VasiuICM.Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`
  (`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`).

The point of this module is the following elementary but repeatedly needed
mechanism: over a field, a *geometrically connected* scheme is in particular
connected, so it has exactly one connected component, namely itself.  Hence
each of its connected components — the objects appearing in the source clause
above — is again geometrically connected over the same base.  Combined with the
stability of geometric connectedness under base change, this reduces the source
clause at the enlarged base `K₀` to geometric connectedness of the component
over the original base field.

Main results.

* `VasiuICM.isIso_of_isOpenImmersion_of_range_eq_connectedComponent` — an open
  immersion whose range is a topological connected component of a *connected*
  ambient scheme is an isomorphism;
* `VasiuICM.connectedSpace_of_geometricallyConnected` — a geometrically
  connected scheme over a field is connected;
* `VasiuICM.geometrically_connectedSpace_component_inclusion` — every connected
  component of a geometrically connected scheme over a field is again
  geometrically connected over that field;
* `VasiuICM.geometrically_connectedSpace_pullback_snd` — geometric connectedness
  is inherited by the base change along any morphism of bases;
* `VasiuICM.geometrically_connectedSpace_component_of_pullback` — the two
  previous facts combined: every connected component of the base change of a
  geometrically connected scheme is geometrically connected over the new base.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace VasiuICM

/-- **A connected component of a connected scheme is the whole scheme.**

Informal source: the step of the proof of `prop:tame-going-up` (§8.1 of
`Vasiu_integral_models_streamlined.tex`) which treats the chosen connected
component of the fibre as the whole space once connectedness is known.

Formally: if `X` is a connected scheme and `i : Y ⟶ X` is an open immersion
whose set-theoretic range is the connected component of the image of some point
of `Y`, then `i` is an isomorphism. -/
theorem isIso_of_isOpenImmersion_of_range_eq_connectedComponent
    {X Y : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i] [ConnectedSpace X] (y : Y)
    (h : Set.range i.base = connectedComponent (i.base y)) : IsIso i := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  have hr : Set.range i.base = Set.univ := by
    rw [h, PreconnectedSpace.connectedComponent_eq_univ]
  ext x
  simp [Scheme.Hom.opensRange, hr]

/-- **A geometrically connected scheme over a field is connected.**

Informal source: the geometric-connectedness clause of Va3 6.2.3 (and of the
proof of `prop:tame-going-up`, §8.1 of
`Vasiu_integral_models_streamlined.tex`); geometric connectedness is the
statement about *all* base changes, and the base change along the identity of
the base field gives ordinary connectedness. -/
theorem connectedSpace_of_geometricallyConnected {X : Scheme.{u}} {K : Type u} [Field K]
    {f : X ⟶ Spec (CommRingCat.of K)}
    (hf : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) f) :
    ConnectedSpace X :=
  self_of_isIntegral_of_geometrically hf

/-- **Every connected component of a geometrically connected scheme over a field
is geometrically connected.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 6.2.3, and the corresponding component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`).

Formally: let `f : X ⟶ Spec K` be geometrically connected and let
`i : Y ⟶ X` be an open immersion whose range is a topological connected
component of `X`.  Then `i ≫ f : Y ⟶ Spec K` is geometrically connected.  The
proof observes that `X` is connected, hence `i` is an isomorphism, and geometric
connectedness is invariant under precomposition with isomorphisms. -/
theorem geometrically_connectedSpace_component_inclusion
    {X Y : Scheme.{u}} {K : Type u} [Field K] {f : X ⟶ Spec (CommRingCat.of K)}
    (hf : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) f)
    (i : Y ⟶ X) [IsOpenImmersion i] (y : Y)
    (h : Set.range i.base = connectedComponent (i.base y)) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) (i ≫ f) := by
  haveI : ConnectedSpace X := connectedSpace_of_geometricallyConnected hf
  haveI : IsIso i := isIso_of_isOpenImmersion_of_range_eq_connectedComponent i y h
  exact MorphismProperty.RespectsIso.precomp _ i f hf

/-- **Geometric connectedness is stable under base change.**

Informal source: Va3 6.2.3 compares components after extending the base from
the reflex-generated field to the comparison base `K₀`; §8.1 of
`Vasiu_integral_models_streamlined.tex` likewise passes to a finite unramified
extension of the base before applying Kummer theory.

Formally: if `f : X ⟶ S` is geometrically connected then so is the projection
`pullback.snd f g : X ×_S T ⟶ T` for any `g : T ⟶ S`. -/
theorem geometrically_connectedSpace_pullback_snd
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (hf : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) f) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) (pullback.snd f g) :=
  MorphismProperty.pullback_snd (P := geometrically fun Z : Scheme.{u} => ConnectedSpace Z)
    f g hf

/-- **Every connected component of the base change of a geometrically connected
scheme is geometrically connected over the new base.**

Informal source: exactly the geometric-connectedness clause of Va3 6.2.3, in
the shape in which it is used: the selected cover component is geometrically
connected over the original generic base, it is then extended to Va3's
comparison base `K₀ = Spec K`, and each connected component of the extension has
to be geometrically connected over `K₀`.

Formally: for `f : X ⟶ S` geometrically connected and `g : Spec K ⟶ S` with `K`
a field, every open immersion `i : Y ⟶ X ×_S Spec K` whose range is a
topological connected component gives a geometrically connected composite
`i ≫ pullback.snd f g : Y ⟶ Spec K`. -/
theorem geometrically_connectedSpace_component_of_pullback
    {X S Y : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ S)
    (g : Spec (CommRingCat.of K) ⟶ S)
    (hf : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) f)
    (i : Y ⟶ pullback f g) [IsOpenImmersion i] (y : Y)
    (h : Set.range i.base = connectedComponent (i.base y)) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) (i ≫ pullback.snd f g) :=
  geometrically_connectedSpace_component_inclusion
    (geometrically_connectedSpace_pullback_snd f g hf) i y h

/-- **The canonical map from the base change of a subscheme is the base change of
its inclusion.**

Informal source: in Va3 6.2.3 and in §8.1 of
`Vasiu_integral_models_streamlined.tex` a connected component `C ⊆ X` of a
variety over a field is extended to a larger base, and the extended component is
regarded as a subscheme of the extended ambient variety.  Formally: for
`i : A ⟶ X`, `g : X ⟶ S` and `h : T ⟶ S`, the canonical morphism
`A ×_S T ⟶ X ×_S T` sits in a pullback square over `i`. -/
theorem isPullback_pullbackLift_comp {A X S T : Scheme.{u}} (i : A ⟶ X) (g : X ⟶ S)
    (h : T ⟶ S) :
    IsPullback
      (pullback.lift (f := g) (g := h) (pullback.fst (i ≫ g) h ≫ i)
        (pullback.snd (i ≫ g) h) (by rw [Category.assoc]; exact pullback.condition))
      (pullback.fst (i ≫ g) h) (pullback.fst g h) i := by
  have t : IsPullback (pullback.snd g h) (pullback.fst g h) h g :=
    (IsPullback.of_hasPullback g h).flip
  have s : IsPullback (pullback.snd (i ≫ g) h) (pullback.fst (i ≫ g) h) h (i ≫ g) :=
    (IsPullback.of_hasPullback (i ≫ g) h).flip
  have key := IsPullback.of_right' s t
  have he : t.lift (pullback.snd (i ≫ g) h) (pullback.fst (i ≫ g) h ≫ i)
      (by rw [s.w, Category.assoc]) =
      pullback.lift (f := g) (g := h) (pullback.fst (i ≫ g) h ≫ i)
        (pullback.snd (i ≫ g) h)
        (by rw [Category.assoc]; exact pullback.condition) := by
    apply pullback.hom_ext
    · rw [t.lift_snd]; simp
    · rw [t.lift_fst]; simp
  rwa [he] at key

/-- **The base change of an open immersion is an open immersion.**

Informal source: the extended component of Va3 6.2.3 is again an open
subscheme of the extended ambient variety; see
`isPullback_pullbackLift_comp`. -/
theorem isOpenImmersion_pullbackLift_comp {A X S T : Scheme.{u}} (i : A ⟶ X) (g : X ⟶ S)
    (h : T ⟶ S) [IsOpenImmersion i] :
    IsOpenImmersion (pullback.lift (f := g) (g := h) (pullback.fst (i ≫ g) h ≫ i)
      (pullback.snd (i ≫ g) h) (by rw [Category.assoc]; exact pullback.condition)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_pullbackLift_comp i g h).flip ‹_›

/-- **The base change of a closed immersion is a closed immersion.**

Informal source: the extended component of Va3 6.2.3 is again a closed
subscheme of the extended ambient variety; see
`isPullback_pullbackLift_comp`. -/
theorem isClosedImmersion_pullbackLift_comp {A X S T : Scheme.{u}} (i : A ⟶ X) (g : X ⟶ S)
    (h : T ⟶ S) [IsClosedImmersion i] :
    IsClosedImmersion (pullback.lift (f := g) (g := h) (pullback.fst (i ≫ g) h ≫ i)
      (pullback.snd (i ≫ g) h) (by rw [Category.assoc]; exact pullback.condition)) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_pullbackLift_comp i g h).flip ‹_›

/-- **A connected clopen subscheme is a connected component.**

Informal source: the identification, in Va3 6.2.3 and in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`), of the
extended component with an honest connected component of the extended ambient
variety.

Formally: if `m : W ⟶ V` is both an open and a closed immersion and `W` is
connected, then the range of `m` is exactly the topological connected component
of the image of any point of `W`. -/
theorem range_eq_connectedComponent_of_clopen_immersion {V W : Scheme.{u}} (m : W ⟶ V)
    [IsOpenImmersion m] [IsClosedImmersion m] [ConnectedSpace W] (w : W) :
    Set.range m.base = connectedComponent (m.base w) := by
  have hclopen : IsClopen (Set.range m.base) :=
    ⟨m.isClosedMap.isClosed_range, m.isOpenMap.isOpen_range⟩
  have hconn : _root_.IsConnected (Set.range m.base) := isConnected_range m.base.hom.continuous
  exact Set.Subset.antisymm
    (hconn.isPreconnected.subset_connectedComponent (Set.mem_range_self w))
    (hclopen.connectedComponent_subset (Set.mem_range_self w))

end VasiuICM

end
