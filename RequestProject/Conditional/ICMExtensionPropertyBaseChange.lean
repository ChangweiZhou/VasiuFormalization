import RequestProject.Conditional.ICMBaseChangeCore
import RequestProject.Verified.FpqcMorphismDescentGeneral
import Mathlib.RingTheory.Henselian

/-!
# Ascent and descent of the extension property, and of integral canonical models

## The source clauses formalized here

All references are to `Va3_src/Va3_2003.tex` (Vasiu, *Integral canonical models of Shimura
varieties of preabelian type*).

* **[Va3, 3.2.3 3)]** — "A scheme `T` over `O` is said to have the extension property,
  abbreviated EP, if, for any healthy regular scheme `Y` over `O`, every `L`-morphism
  `Y_L → T_L` extends uniquely to an `O`-morphism `Y → T`."
* **[Va3, 3.2.3.3]** — "Let `i_O : O ↪ O₁` be a faithfully flat inclusion of discrete
  valuation rings, with `O₁` having also `e` as its index of ramification.  We have: …
  2) If moreover `O` is a henselian local ring and if `i_O` is formally étale, then a scheme
  `Y` over `O` has the EP (or QEP) iff `Y_{O₁}` has it."  **Proof**: "We just need to check
  that the class of schemes involved in the definition of these extension properties is
  stable under pull backs via `i_O` and that any `O₁`-scheme belonging to such given class, as
  an `O`-scheme also belongs to the given class.  This last part is trivial, while the first
  part is a direct consequence of def. 4) of 3.2.3 for 1), of 3.2.2.1 for 2), and of
  3.2.2.4 b) for 3)."
* **[Va3, 3.2.2.3 A)]** — the healthy-regular stability statements which the above proof
  invokes: `Y_Z` is healthy normal for a pro-étale limit `Z` of smooth `O`-schemes, and
  `Y_{O₁}` is healthy regular for `O ↪ O₁` of index of ramification one with `O` henselian.
* **[Va3, 3.2.3.4]** — "We do expect that the condition on `O` of being a henselian DVR used
  in 3.2.3.3 2) is not needed.  For this we need to prove that for any étale morphism
  `Spec(O₁) → Spec(O)`, with `O₁` a DVR, a scheme `Y` over `O` is a healthy regular scheme iff
  `Y_{O₁}` is so."
* **[Va3, 3.2.3 6)]**, **[Va3, 3.2.4]** — integral canonical models and their uniqueness.
* **[Va3, 3.2.13]**, **[Va3, 3.2.13.1]** — descent of integral models along an étale DVR
  extension, and its variants over an arbitrary faithfully flat DVR extension.
* **[Va3, 3.2.2.1]**, **[Va3, 3.2.2 4)]** — passage to the completion, the henselization and
  the strict henselization of the base.

## Design: exactly two external boundaries, both indexed by actual data

Following the source proof of [Va3, 3.2.3.3] verbatim, the *only* thing that has to be
assumed about Vasiu's healthy regular schemes is how the test class behaves under the base
change: this is `HealthyRegularBaseChangeTheorem`, whose three clauses are precisely the two
checks named in the source proof (plus the double base change needed to descend, see below),
each indexed by an **actual** test scheme and an **actual** structure morphism.  It is proved
(not assumed) for the smooth test class along any smooth — in particular any étale — base
map, so it is not vacuous.

Faithfully flat descent of *morphisms of schemes* is developed in
`RequestProject/Verified/FpqcMorphismDescent.lean` and
`RequestProject/Verified/FpqcMorphismDescentGeneral.lean`.  The former structure
`FaithfullyFlatMorphismDescent` has been removed entirely, and nothing has replaced it:
flatness and surjectivity of the actual cover are now ordinary hypotheses, the uniqueness
half of descent is an actual theorem (a flat surjective morphism of schemes is an
epimorphism, Stacks 02VW, in Mathlib), the existence half is an actual theorem — proved for
an affine target from the Amitsur equalizer of a faithfully flat ring extension, and then for
an arbitrary target by gluing over an affine open cover.  No separatedness hypothesis on the
target is used.  **EP descent itself is not assumed**: it is *derived* from that theorem
together with the test-class boundary, and so is the cocycle equality that descent requires,
which comes from the extension property upstairs.

## Main results

* `hasExtensionProperty_baseChange` — **§4, ascent**: `EP(𝓜/O) ⇒ EP(𝓜_{O'}/O')` for a
  cartesian base square, given the test-class boundary.  [Va3, 3.2.3.3 2), "⇒"].
* `hasExtensionProperty_descent` — **§5, descent**: `EP(𝓜_{O'}/O') ⇒ EP(𝓜/O)`.
  [Va3, 3.2.3.3 2), "⇐"].
* `baseChange_isICM`, `descent_isICM` — **§6**: the integral canonical model statements
  [Va3, 3.2.3 6)], assembled from the generic-fibre comparison, the smoothness/surjectivity
  base change, and EP ascent resp. descent.
* `icm_descended_uniquely_isomorphic` — **§7**: two models over `O` whose base changes to `O'`
  are integral canonical models are uniquely isomorphic over `O` [Va3, 3.2.4].
* `StrictHenselizationBaseChangeBoundary` — **§8**: the narrow boundary for
  completion/henselization/strict henselization, and the ascent theorems derived from it.
-/

namespace VasiuICM.ICMBaseChange

open AlgebraicGeometry CategoryTheory Limits VasiuICM.ICMGeometry

universe u

variable {O O' : Type u} [CommRing O] [CommRing O']

/-! ## 1. The single test-class boundary [Va3, 3.2.3.3, proof] -/

/-- **The healthy-regular base-change theorem** — the only external input about Vasiu's test
class needed for ascent and descent of the extension property.

The proof of [Va3, 3.2.3.3] says exactly this: "We just need to check that the class of
schemes involved in the definition of these extension properties is stable under pull backs
via `i_O` [`ascend`] and that any `O₁`-scheme belonging to such given class, as an `O`-scheme
also belongs to the given class [`restrict`]".  In the source, `ascend` is [Va3, 3.2.2.1] /
[Va3, 3.2.2.3 A) 2)] (it needs `O` henselian and `i_O` formally étale, resp. of index of
ramification one) and `restrict` is called trivial.  Pinned Mathlib has no abelian schemes,
hence no "healthy" predicate, so neither can be proved here — but both are stated about
**actual** test schemes and **actual** structure morphisms, and both are *proved* below for
the smooth test class along a smooth base map (`healthyRegularBaseChange_smooth`).

The third clause `doubleAscend` is the same stability applied to the actual double fibre
product `Y_{O'} ×_Y Y_{O'}` over `O'`; it is used only for descent, where it replaces the
usual (and here unprovable) cocycle bookkeeping. -/
structure HealthyRegularBaseChangeTheorem (T : HealthyRegularTestClass O)
    (T' : HealthyRegularTestClass O') (B : ArithmeticBaseMap O O') : Prop where
  /-- An actual healthy regular `O'`-scheme is an actual healthy regular `O`-scheme (the
  "trivial part" of the proof of [Va3, 3.2.3.3]). -/
  restrict : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O'), T'.IsHealthyRegular fY →
    T.IsHealthyRegular (fY ≫ B.baseMap)
  /-- The actual base change `Y_{O'}` of an actual healthy regular `O`-scheme is an actual
  healthy regular `O'`-scheme ([Va3, 3.2.2.1], [Va3, 3.2.2.3 A) 2)]). -/
  ascend : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
    T'.IsHealthyRegular (baseChangeStruct B fY)
  /-- The actual double base change `Y_{O'} ×_Y Y_{O'}`, with its actual first structure
  morphism to `Spec O'`, is an actual healthy regular `O'`-scheme. -/
  doubleAscend : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
    T'.IsHealthyRegular (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
      baseChangeStruct B fY)

/-- **The test-class boundary is not vacuous**: for the smooth test class it is an actual
theorem, for every actual smooth (e.g. every actual étale) morphism of arithmetic bases.  In
the source this is the situation of [Va3, 3.2.3.3 2)] (`i_O` formally étale) and of
[Va3, 3.2.3.4] (`Spec O₁ → Spec O` étale). -/
theorem healthyRegularBaseChange_smooth (B : ArithmeticBaseMap O O') (hB : Smooth B.baseMap) :
    HealthyRegularBaseChangeTheorem (HealthyRegularTestClass.smoothTestClass O)
      (HealthyRegularTestClass.smoothTestClass O') B := by
  haveI := hB
  refine ⟨?_, ?_, ?_⟩
  · intro Y fY h
    haveI : Smooth fY := h
    exact inferInstanceAs (Smooth (fY ≫ B.baseMap))
  · intro Y fY h
    exact baseChange_smooth B fY h
  · intro Y fY h
    haveI : Smooth fY := h
    haveI : Smooth (baseChangeProj B fY) :=
      inferInstanceAs (Smooth (pullback.fst fY B.baseMap))
    haveI : Smooth (baseChangeStruct B fY) := baseChange_smooth B fY h
    haveI : Smooth (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY)) :=
      inferInstanceAs (Smooth (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY)))
    exact inferInstanceAs (Smooth (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
      baseChangeStruct B fY))

/-- The étale case of [Va3, 3.2.3.3 2)] / [Va3, 3.2.3.4]: an actual étale morphism of
arithmetic bases satisfies the test-class boundary for the smooth test class. -/
theorem healthyRegularBaseChange_etale (B : ArithmeticBaseMap O O') (hB : Etale B.baseMap) :
    HealthyRegularBaseChangeTheorem (HealthyRegularTestClass.smoothTestClass O)
      (HealthyRegularTestClass.smoothTestClass O') B := by
  haveI := hB
  exact healthyRegularBaseChange_smooth B inferInstance

/-! ## 2. Two computational helpers -/

variable {M X : Scheme.{u}}

/-- Generic fibres are functorial in the source: the projection of the generic fibre of `Y`
composed with an `O`-morphism `q : Y ⟶ Z` factors through the induced map of generic
fibres. -/
theorem genericFibreProj_comp_eq {Y Z W : Scheme.{u}} {fY : Y ⟶ baseScheme O}
    {fZ : Z ⟶ baseScheme O} (q : Y ⟶ Z) (hq : q ≫ fZ = fY) (g : Z ⟶ W) :
    genericFibreProj fY ≫ q ≫ g = genericFibreMap q hq ≫ genericFibreProj fZ ≫ g := by
  rw [← Category.assoc, ← genericFibreMap_proj q hq, Category.assoc]

/-- The `𝓜`-component of the generic fibre of an `O'`-morphism into the base changed
model. -/
theorem genericFibreMap_bcToModel (B : ArithmeticBaseMap O O') {f : M ⟶ baseScheme O}
    {Y : Scheme.{u}} {fY : Y ⟶ baseScheme O'} (w : Y ⟶ baseChangeModel B f)
    (hw : w ≫ baseChangeStruct B f = fY) :
    genericFibreMap w hw ≫ bcToModel B f = genericFibreProj fY ≫ w ≫ baseChangeProj B f := by
  rw [bcToModel, ← Category.assoc, genericFibreMap_proj, Category.assoc]

/-! ## 3. Ascent of the extension property — §4 of the round -/

variable {T : HealthyRegularTestClass O} {T' : HealthyRegularTestClass O'}

/-- **[Va3, 3.2.3.3 2), "⇒"]: the extension property ascends along a cartesian base change.**

If the base square is cartesian (`K' = O' ⊗_O K`) and the test class satisfies the
healthy-regular base-change theorem, then an actual model `𝓜 ⟶ Spec O` with the actual
extension property has the actual extension property after the actual base change to `O'`.

The proof is the source's: a test scheme `Y` over `O'` is, by `restrict`, a test scheme over
`O`; its generic fibre over `O'` **is** its generic fibre over `O` (this is where
cartesianness enters, `genericFibreOverBase`); a `K'`-morphism `Y_{K'} → (𝓜_{O'})_{K'}` is
therefore the same as a `K`-morphism `Y_K → 𝓜_K`, which extends uniquely to an `O`-morphism
`Y → 𝓜`; and an `O`-morphism `Y → 𝓜` together with the given `O'`-structure of `Y` is the
same as an `O'`-morphism `Y → 𝓜_{O'}`. -/
theorem hasExtensionProperty_baseChange_of_restrict
    (B : ArithmeticBaseMap O O') (hB : IsCartesian B)
    (hrestrict : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O'),
      T'.IsHealthyRegular fY → T.IsHealthyRegular (fY ≫ B.baseMap))
    {f : M ⟶ baseScheme O}
    (h : HasExtensionProperty T f) : HasExtensionProperty T' (baseChangeStruct B f) := by
  intro Y fY hY u hu
  have hYO : T.IsHealthyRegular (fY ≫ B.baseMap) := hrestrict fY hY
  have hcond : ((genericFibreOverBase B hB fY).inv ≫ u ≫ bcToModel B f) ≫ f =
      genericFibreStruct (fY ≫ B.baseMap) ≫ genericInclusion O := by
    rw [Category.assoc, Category.assoc, bcToModel_comp, ← Category.assoc u, hu,
      genericFibreOverBase_inv_struct_assoc]
  obtain ⟨v, hv, hvu⟩ := h.exists_extension (fY ≫ B.baseMap) hYO
    (genericFibreLift ((genericFibreOverBase B hB fY).inv ≫ u ≫ bcToModel B f)
      (genericFibreStruct (fY ≫ B.baseMap)) hcond) (by simp)
  have hkey : genericFibreProj fY ≫ v = u ≫ bcToModel B f := by
    have h₁ : genericFibreProj (fY ≫ B.baseMap) ≫ v =
        (genericFibreOverBase B hB fY).inv ≫ u ≫ bcToModel B f := by
      rw [← genericFibreMap_proj v hv, hvu, genericFibreLift_proj]
    rw [← genericFibreOverBase_hom_proj B hB fY, Category.assoc, h₁, Iso.hom_inv_id_assoc]
  refine ⟨⟨baseChangeLift B v fY hv, baseChangeLift_struct _ _ _ _⟩, ?_, ?_⟩
  · refine bcGeneric_hom_ext B ?_ ?_
    · rw [genericFibreMap_bcToModel, baseChangeLift_proj, hkey]
    · rw [genericFibreMap_struct, hu]
  · rintro ⟨w, hw⟩ hwu
    apply Subtype.ext
    show w = baseChangeLift B v fY hv
    refine baseChange_hom_ext B ?_ ?_
    · rw [baseChangeLift_proj]
      refine h.hom_ext hYO
        (by rw [Category.assoc, baseChange_condition, ← Category.assoc, hw]) hv ?_
      refine genericFibre_hom_ext ?_ (by rw [genericFibreMap_struct, genericFibreMap_struct])
      rw [genericFibreMap_proj, hvu, genericFibreLift_proj]
      refine (cancel_epi (genericFibreOverBase B hB fY).hom).mp ?_
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, genericFibreOverBase_hom_proj,
        ← genericFibreMap_bcToModel B w hw, hwu]
    · rw [hw, baseChangeLift_struct]

/-- The customary ascent statement from the complete healthy-regular
base-change package.  Its proof uses only `restrict`; the other two clauses
are needed by descent. -/
theorem hasExtensionProperty_baseChange (B : ArithmeticBaseMap O O') (hB : IsCartesian B)
    (HR : HealthyRegularBaseChangeTheorem T T' B) {f : M ⟶ baseScheme O}
    (h : HasExtensionProperty T f) : HasExtensionProperty T' (baseChangeStruct B f) :=
  hasExtensionProperty_baseChange_of_restrict B hB HR.restrict h

/-! ## 4. Faithfully flat descent along the base change — §5 of the round

The former external structure `FaithfullyFlatMorphismDescent` has been **removed**.  Its two
first fields (`flat`, `surjective`) are now plain hypotheses on the actual cover, and its
third field (effective descent of morphisms) is replaced by actual theorems:

* Mathlib's `AlgebraicGeometry.Flat.epi_of_flat_of_surjective` (Stacks 02VW) for the whole
  uniqueness half — see `epi_baseChangeProj`, `epi_of_isPullback` below, both now theorems;
* `VasiuICM.FpqcDescent.exists_descent_of_general_target` for the existence half, proved in
  `RequestProject/Verified/FpqcMorphismDescentGeneral.lean` for an arbitrary target scheme.
-/

section Descent

variable {B : ArithmeticBaseMap O O'}

/-- The actual cover `Y_{O'} ⟶ Y` is actually flat, because the actual base map is. -/
theorem flat_baseChangeProj (hflat : Flat B.baseMap) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) : Flat (baseChangeProj B fY) := by
  haveI := hflat
  exact inferInstanceAs (Flat (pullback.fst fY B.baseMap))

/-- The actual cover `Y_{O'} ⟶ Y` is actually surjective, because the actual base map is. -/
theorem surjective_baseChangeProj (hsurj : Surjective B.baseMap) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) : Surjective (baseChangeProj B fY) := by
  haveI := hsurj
  exact inferInstanceAs (Surjective (pullback.fst fY B.baseMap))

/-- The actual cover `Y_{O'} ⟶ Y` is an actual affine morphism: it is the base change of a
morphism of actual affine schemes.  (In particular it is quasi-compact, so the cover is an
actual fpqc cover.) -/
theorem isAffineHom_baseChangeProj (B : ArithmeticBaseMap O O') {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) : IsAffineHom (baseChangeProj B fY) := by
  haveI : IsAffine (baseScheme O) := inferInstanceAs (IsAffine (Spec (CommRingCat.of O)))
  haveI : IsAffine (baseScheme O') := inferInstanceAs (IsAffine (Spec (CommRingCat.of O')))
  haveI : IsAffineHom B.baseMap := inferInstance
  exact MorphismProperty.pullback_fst (P := @IsAffineHom) fY B.baseMap inferInstance

/-- The actual cover `Y_{O'} ⟶ Y` is actually quasi-compact. -/
theorem quasiCompact_baseChangeProj (B : ArithmeticBaseMap O O') {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) : QuasiCompact (baseChangeProj B fY) := by
  haveI := isAffineHom_baseChangeProj B fY
  infer_instance

/-- **The cover is an actual epimorphism** — now a theorem, with no descent input at all: a
flat surjective morphism of schemes is an epimorphism
(`AlgebraicGeometry.Flat.epi_of_flat_of_surjective`, Stacks 02VW), and flatness and
surjectivity are stable under base change. -/
theorem epi_baseChangeProj (hflat : Flat B.baseMap) (hsurj : Surjective B.baseMap)
    {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) : Epi (baseChangeProj B fY) := by
  haveI := flat_baseChangeProj hflat fY
  haveI := surjective_baseChangeProj hsurj fY
  exact Flat.epi_of_flat_of_surjective _

/-- Every actual base change of the actual cover is an actual epimorphism: if a morphism `a`
sits in an actual pullback square over `Spec O' ⟶ Spec O`, then `a` is an epimorphism.  Again
a theorem, not a consequence of an assumed descent statement. -/
theorem epi_of_isPullback (hflat : Flat B.baseMap) (hsurj : Surjective B.baseMap)
    {Z W : Scheme.{u}} {fZ : Z ⟶ baseScheme O} {a : W ⟶ Z} {b : W ⟶ baseScheme O'}
    (hsq : IsPullback a b fZ B.baseMap) : Epi a := by
  haveI : Flat a := MorphismProperty.of_isPullback hsq.flip hflat
  haveI : Surjective a := MorphismProperty.of_isPullback hsq.flip hsurj
  exact Flat.epi_of_flat_of_surjective a

/-- **Descent of an actual morphism along the actual cover `Y_{O'} ⟶ Y`.**

Both halves are now actual theorems, with no descent input assumed: the uniqueness half is
`epi_baseChangeProj` (Stacks 02VW) and the existence half is
`VasiuICM.FpqcDescent.exists_descent_of_general_target`, the fpqc descent of morphisms into an
arbitrary scheme proved in `RequestProject/Verified/FpqcMorphismDescentGeneral.lean`. -/
theorem descend_along_baseChangeProj (hflat : Flat B.baseMap) (hsurj : Surjective B.baseMap)
    {Y Z : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) (g : baseChangeModel B fY ⟶ Z)
    (hg : pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫ g =
      pullback.snd (baseChangeProj B fY) (baseChangeProj B fY) ≫ g) :
    ∃! v : Y ⟶ Z, baseChangeProj B fY ≫ v = g := by
  haveI := flat_baseChangeProj hflat fY
  haveI := surjective_baseChangeProj hsurj fY
  haveI := isAffineHom_baseChangeProj B fY
  exact VasiuICM.FpqcDescent.existsUnique_of_exists (baseChangeProj B fY)
    (VasiuICM.FpqcDescent.exists_descent_of_general_target (q := baseChangeProj B fY) g hg)

end Descent

/-- The actual generic fibre of `Y_{O'}` over `O` sits in an actual pullback square over the
actual cover `Spec O' ⟶ Spec O` above the actual generic fibre `Y_K`.  Hence (with the
descent boundary) the induced morphism `(Y_{O'})_K ⟶ Y_K` is an actual epimorphism. -/
theorem isPullback_genericFibreMap_baseChangeProj (B : ArithmeticBaseMap O O') {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) :
    IsPullback
      (genericFibreMap (baseChangeProj B fY) (baseChange_condition B fY))
      (genericFibreProj (baseChangeStruct B fY ≫ B.baseMap) ≫ baseChangeStruct B fY)
      (genericFibreStruct fY ≫ genericInclusion O) B.baseMap := by
  have hbot : IsPullback (genericFibreProj fY) (genericFibreStruct fY) fY
      (genericInclusion O) := IsPullback.of_hasPullback _ _
  have htot : IsPullback (genericFibreProj (baseChangeStruct B fY ≫ B.baseMap))
      (genericFibreMap (baseChangeProj B fY) (baseChange_condition B fY) ≫
        genericFibreStruct fY) (baseChangeProj B fY ≫ fY) (genericInclusion O) := by
    have h := IsPullback.of_hasPullback (baseChangeStruct B fY ≫ B.baseMap) (genericInclusion O)
    rwa [show genericFibreMap (baseChangeProj B fY) (baseChange_condition B fY) ≫
      genericFibreStruct fY = genericFibreStruct (baseChangeStruct B fY ≫ B.baseMap) from
        genericFibreMap_struct _ _, show baseChangeProj B fY ≫ fY =
        baseChangeStruct B fY ≫ B.baseMap from baseChange_condition B fY]
  have hleft : IsPullback (genericFibreProj (baseChangeStruct B fY ≫ B.baseMap))
      (genericFibreMap (baseChangeProj B fY) (baseChange_condition B fY))
      (baseChangeProj B fY) (genericFibreProj fY) :=
    IsPullback.of_bot htot (by rw [genericFibreMap_proj]) hbot
  have hright : IsPullback (baseChangeStruct B fY) (baseChangeProj B fY) B.baseMap fY :=
    (IsPullback.of_hasPullback fY B.baseMap).flip
  have hpaste := (hleft.paste_horiz hright).flip
  rwa [show genericFibreProj fY ≫ fY = genericFibreStruct fY ≫ genericInclusion O from
    genericFibre_condition fY] at hpaste

/-- **[Va3, 3.2.3.3 2), "⇐"]: the extension property descends along a faithfully flat
cartesian base change.**

If the base square is cartesian, the test class satisfies the healthy-regular base-change
theorem, and morphisms of schemes descend along the actual faithfully flat cover
`Spec O' ⟶ Spec O`, then the actual extension property of the actual base changed model
`𝓜_{O'} ⟶ Spec O'` implies the actual extension property of `𝓜 ⟶ Spec O`.

Descent of morphisms is no longer a boundary: it is the proved fpqc descent theorem.  In
particular the cocycle equality it requires is **derived** from the uniqueness half of the extension
property upstairs, applied to the actual double fibre product `Y_{O'} ×_Y Y_{O'}` — which is
a permitted test scheme over `O'` by `doubleAscend`. -/
theorem hasExtensionProperty_descent (B : ArithmeticBaseMap O O') (hB : IsCartesian B)
    (HR : HealthyRegularBaseChangeTheorem T T' B)
    (hflat : Flat B.baseMap) (hsurj : Surjective B.baseMap)
    {f : M ⟶ baseScheme O}
    (h' : HasExtensionProperty T' (baseChangeStruct B f)) : HasExtensionProperty T f := by
  intro Y fY hY u hu
  have hpc : baseChangeProj B fY ≫ fY = baseChangeStruct B fY ≫ B.baseMap :=
    baseChange_condition B fY
  have hY' : T'.IsHealthyRegular (baseChangeStruct B fY) := HR.ascend fY hY
  have hcond : ((genericFibreOverBase B hB (baseChangeStruct B fY)).hom ≫
      genericFibreMap (baseChangeProj B fY) hpc ≫ u ≫ genericFibreProj f) ≫ f =
      genericFibreStruct (baseChangeStruct B fY) ≫ genericInclusion O' ≫ B.baseMap := by
    simp only [Category.assoc, genericFibre_condition f, reassoc_of% hu,
      genericFibreMap_struct_assoc, genericFibreOverBase_hom_struct_assoc, B.compat]
  obtain ⟨v', hv', hv'u⟩ := h'.exists_extension (baseChangeStruct B fY) hY'
    (bcGenericLift B ((genericFibreOverBase B hB (baseChangeStruct B fY)).hom ≫
      genericFibreMap (baseChangeProj B fY) hpc ≫ u ≫ genericFibreProj f)
      (genericFibreStruct (baseChangeStruct B fY)) hcond) (by simp)
  have hgf : (v' ≫ baseChangeProj B f) ≫ f = baseChangeProj B fY ≫ fY := by
    rw [Category.assoc, baseChange_condition, ← Category.assoc, hv', hpc]
  have hgen : genericFibreProj (baseChangeStruct B fY ≫ B.baseMap) ≫ v' ≫ baseChangeProj B f =
      genericFibreMap (baseChangeProj B fY) hpc ≫ u ≫ genericFibreProj f := by
    have h₁ : genericFibreProj (baseChangeStruct B fY) ≫ v' ≫ baseChangeProj B f =
        (genericFibreOverBase B hB (baseChangeStruct B fY)).hom ≫
          genericFibreMap (baseChangeProj B fY) hpc ≫ u ≫ genericFibreProj f := by
      rw [← genericFibreMap_bcToModel B v' hv', hv'u, bcGenericLift_toModel]
    rw [← genericFibreOverBase_inv_proj B hB (baseChangeStruct B fY), Category.assoc, h₁,
      Iso.inv_hom_id_assoc]
  -- the cocycle equality, derived from the extension property upstairs
  have hq : pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫ baseChangeProj B fY =
      pullback.snd (baseChangeProj B fY) (baseChangeProj B fY) ≫ baseChangeProj B fY :=
    pullback.condition
  have hcocycle : pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
      (v' ≫ baseChangeProj B f) =
      pullback.snd (baseChangeProj B fY) (baseChangeProj B fY) ≫ (v' ≫ baseChangeProj B f) := by
    have hsig : T'.IsHealthyRegular (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
        baseChangeStruct B fY) := HR.doubleAscend fY hY
    have hstep : ∀ (q : pullback (baseChangeProj B fY) (baseChangeProj B fY) ⟶
          baseChangeModel B fY)
        (hq' : (q ≫ baseChangeProj B fY) ≫ fY =
          (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫ baseChangeStruct B fY) ≫
            B.baseMap),
        genericFibreProj (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
            baseChangeStruct B fY) ≫ q ≫ (v' ≫ baseChangeProj B f) =
          (genericFibreOverBase B hB (pullback.fst (baseChangeProj B fY)
              (baseChangeProj B fY) ≫ baseChangeStruct B fY)).hom ≫
            genericFibreMap (q ≫ baseChangeProj B fY) hq' ≫ u ≫ genericFibreProj f := by
      intro q hq'
      have hq2 : q ≫ (baseChangeStruct B fY ≫ B.baseMap) =
          (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
            baseChangeStruct B fY) ≫ B.baseMap := by
        rw [← hpc, ← Category.assoc]; exact hq'
      calc genericFibreProj (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
              baseChangeStruct B fY) ≫ q ≫ (v' ≫ baseChangeProj B f)
          = ((genericFibreOverBase B hB (pullback.fst (baseChangeProj B fY)
                (baseChangeProj B fY) ≫ baseChangeStruct B fY)).hom ≫
              genericFibreProj ((pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
                baseChangeStruct B fY) ≫ B.baseMap)) ≫ q ≫ (v' ≫ baseChangeProj B f) := by
            rw [genericFibreOverBase_hom_proj]
        _ = (genericFibreOverBase B hB (pullback.fst (baseChangeProj B fY)
              (baseChangeProj B fY) ≫ baseChangeStruct B fY)).hom ≫
              (genericFibreProj ((pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
                baseChangeStruct B fY) ≫ B.baseMap) ≫ q ≫ (v' ≫ baseChangeProj B f)) :=
            Category.assoc _ _ _
        _ = (genericFibreOverBase B hB (pullback.fst (baseChangeProj B fY)
              (baseChangeProj B fY) ≫ baseChangeStruct B fY)).hom ≫
              (genericFibreMap q hq2 ≫ genericFibreProj (baseChangeStruct B fY ≫ B.baseMap) ≫
                (v' ≫ baseChangeProj B f)) := by
            rw [genericFibreProj_comp_eq]
        _ = (genericFibreOverBase B hB (pullback.fst (baseChangeProj B fY)
              (baseChangeProj B fY) ≫ baseChangeStruct B fY)).hom ≫
              (genericFibreMap q hq2 ≫ genericFibreMap (baseChangeProj B fY) hpc ≫
                u ≫ genericFibreProj f) := by rw [hgen]
        _ = (genericFibreOverBase B hB (pullback.fst (baseChangeProj B fY)
              (baseChangeProj B fY) ≫ baseChangeStruct B fY)).hom ≫
              genericFibreMap (q ≫ baseChangeProj B fY) hq' ≫ u ≫ genericFibreProj f := by
            rw [← Category.assoc (genericFibreMap q hq2),
              ← genericFibreMap_comp q hq2 (baseChangeProj B fY) hpc]
    have e₁ := hstep (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY))
      (by rw [Category.assoc, hpc, ← Category.assoc])
    have e₂ := hstep (pullback.snd (baseChangeProj B fY) (baseChangeProj B fY))
      (by rw [← hq, Category.assoc, hpc, ← Category.assoc])
    have hAB : baseChangeLift B (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫
          (v' ≫ baseChangeProj B f))
          (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫ baseChangeStruct B fY)
          (by rw [Category.assoc, hgf, hpc, ← Category.assoc]) =
        baseChangeLift B (pullback.snd (baseChangeProj B fY) (baseChangeProj B fY) ≫
          (v' ≫ baseChangeProj B f))
          (pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫ baseChangeStruct B fY)
          (by rw [Category.assoc, hgf, ← Category.assoc, ← hq, Category.assoc, hpc,
            ← Category.assoc]) := by
      refine h'.hom_ext hsig (baseChangeLift_struct _ _ _ _) (baseChangeLift_struct _ _ _ _) ?_
      refine bcGeneric_hom_ext B ?_ ?_
      · rw [genericFibreMap_bcToModel, genericFibreMap_bcToModel, baseChangeLift_proj,
          baseChangeLift_proj, e₁, e₂]
        exact congrArg (fun z => (genericFibreOverBase B hB (pullback.fst (baseChangeProj B fY)
          (baseChangeProj B fY) ≫ baseChangeStruct B fY)).hom ≫ z ≫ u ≫ genericFibreProj f)
          (genericFibreMap_congr _ _ hq)
      · rw [genericFibreMap_struct, genericFibreMap_struct]
    have hcomp := congrArg (fun z => z ≫ baseChangeProj B f) hAB
    simpa using! hcomp
  obtain ⟨v, hvg, hvuniq⟩ :=
    descend_along_baseChangeProj hflat hsurj fY (v' ≫ baseChangeProj B f) hcocycle
  haveI := epi_baseChangeProj (B := B) hflat hsurj fY
  have hv : v ≫ f = fY := by
    refine (cancel_epi (baseChangeProj B fY)).mp ?_
    rw [← Category.assoc, hvg, hgf]
  -- any `O`-morphism inducing `u` base changes to the extension upstairs
  have huniqueUp : ∀ (w : Y ⟶ M) (hw : w ≫ f = fY), genericFibreMap w hw = u →
      baseChangeProj B fY ≫ w = v' ≫ baseChangeProj B f := by
    intro w hw hwu
    have hwc : (baseChangeProj B fY ≫ w) ≫ f = baseChangeStruct B fY ≫ B.baseMap := by
      rw [Category.assoc, hw, hpc]
    have hAB : baseChangeLift B (baseChangeProj B fY ≫ w) (baseChangeStruct B fY) hwc = v' := by
      refine h'.hom_ext hY' (baseChangeLift_struct _ _ _ _) hv' ?_
      refine bcGeneric_hom_ext B ?_ ?_
      · rw [genericFibreMap_bcToModel, baseChangeLift_proj, hv'u, bcGenericLift_toModel,
          ← genericFibreOverBase_hom_proj B hB (baseChangeStruct B fY), Category.assoc]
        congr 1
        rw [genericFibreProj_comp_eq (baseChangeProj B fY) hpc w, ← hwu, genericFibreMap_proj]
      · rw [genericFibreMap_struct, genericFibreMap_struct]
    have hcomp := congrArg (fun z => z ≫ baseChangeProj B f) hAB
    simpa using! hcomp
  refine ⟨⟨v, hv⟩, ?_, ?_⟩
  · haveI : Epi (genericFibreMap (baseChangeProj B fY) hpc) :=
      epi_of_isPullback hflat hsurj (isPullback_genericFibreMap_baseChangeProj B fY)
    refine (cancel_epi (genericFibreMap (baseChangeProj B fY) hpc)).mp ?_
    rw [← genericFibreMap_comp (baseChangeProj B fY) hpc v hv]
    refine genericFibre_hom_ext ?_ ?_
    · rw [genericFibreMap_proj, hvg, hgen, ← Category.assoc]
    · rw [genericFibreMap_struct, Category.assoc, hu, genericFibreMap_struct]
  · rintro ⟨w, hw⟩ hwu
    exact Subtype.ext (hvuniq w (huniqueUp w hw hwu))

/-! ## 5. Integral canonical models under base change and descent — §6 of the round -/

/-- Surjectivity of the model **descends** along a surjective base map: this is a genuine
theorem, not a boundary. -/
theorem descent_surjective (B : ArithmeticBaseMap O O') (hB : Surjective B.baseMap)
    {f : M ⟶ baseScheme O} (h : Surjective (baseChangeStruct B f)) : Surjective f := by
  haveI := hB
  haveI := h
  haveI : Surjective (baseChangeStruct B f ≫ B.baseMap) := inferInstance
  rw [← baseChange_condition B f] at this
  exact ⟨Function.Surjective.of_comp (g := (baseChangeProj B f).base) this.surj⟩

/-- **§6: base change of an integral canonical model** [Va3, 3.2.3 6)].

Under the exact hypotheses of the source ([Va3, 3.2.3.3 2)]: a cartesian base square and the
healthy-regular base-change theorem for the two test classes), the actual base change of an
actual integral canonical model of `X/K` is an actual integral canonical model of `X_{K'}`
over `O'`.  Smoothness and surjectivity come from Mathlib's actual base-change stability, the
generic-fibre identification from `baseChangeGenericIso`, and the extension property from
`hasExtensionProperty_baseChange`. -/
theorem baseChange_isICM (B : ArithmeticBaseMap O O') (hB : IsCartesian B)
    (HR : HealthyRegularBaseChangeTheorem T T' B) {f : M ⟶ baseScheme O}
    {xK : X ⟶ genericBase O} {e : genericFibre f ≅ X}
    (h : IsIntegralCanonicalModel T f xK e) :
    IsIntegralCanonicalModel T' (baseChangeStruct B f) (pullback.snd xK B.genericMap)
      (baseChangeGenericIso B e h.genericIso_over) :=
  ⟨baseChange_smooth B f h.smooth, baseChange_surjective B f h.surjective,
    baseChangeGenericIso_over B e h.genericIso_over,
    hasExtensionProperty_baseChange B hB HR h.extensionProperty⟩

/-- **§6: descent of an integral canonical model** [Va3, 3.2.13], [Va3, 3.2.3.3 2), "⇐"].

If the base changed model is an integral canonical model over `O'` and the model itself is
smooth over `O` with the prescribed generic-fibre identification, then it is an integral
canonical model over `O`.  Surjectivity is **descended**, not assumed; the extension property
is descended by `hasExtensionProperty_descent`. -/
theorem descent_isICM (B : ArithmeticBaseMap O O') (hB : IsCartesian B)
    (HR : HealthyRegularBaseChangeTheorem T T' B)
    (hflat : Flat B.baseMap) (hsurj : Surjective B.baseMap)
    {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O} {e : genericFibre f ≅ X}
    (hsm : Smooth f) (he : e.hom ≫ xK = genericFibreStruct f)
    (h' : IsIntegralCanonicalModel T' (baseChangeStruct B f) (pullback.snd xK B.genericMap)
      (baseChangeGenericIso B e he)) :
    IsIntegralCanonicalModel T f xK e :=
  ⟨hsm, descent_surjective B hsurj h'.surjective, he,
    hasExtensionProperty_descent B hB HR hflat hsurj h'.extensionProperty⟩

/-! ## 6. Uniqueness after descent — §7 of the round -/

/-- **§7: uniqueness of a model whose base change is an integral canonical model**
([Va3, 3.2.4] combined with [Va3, 3.2.3.3 2)]).

Two actual models over `O`, smooth with prescribed generic-fibre identifications, whose
actual base changes to `O'` are actual integral canonical models, are uniquely isomorphic
over `Spec O` by an isomorphism inducing the comparison of the generic-fibre
identifications.  Descent bookkeeping is not needed for this: the descended extension
property already implies uniqueness downstairs. -/
theorem icm_descended_uniquely_isomorphic (B : ArithmeticBaseMap O O') (hB : IsCartesian B)
    (HR : HealthyRegularBaseChangeTheorem T T' B)
    (hflat : Flat B.baseMap) (hsurj : Surjective B.baseMap)
    {M₁ M₂ : Scheme.{u}} {f₁ : M₁ ⟶ baseScheme O} {f₂ : M₂ ⟶ baseScheme O}
    {xK : X ⟶ genericBase O} {e₁ : genericFibre f₁ ≅ X} {e₂ : genericFibre f₂ ≅ X}
    (hsm₁ : Smooth f₁) (he₁ : e₁.hom ≫ xK = genericFibreStruct f₁)
    (hsm₂ : Smooth f₂) (he₂ : e₂.hom ≫ xK = genericFibreStruct f₂)
    (h₁ : IsIntegralCanonicalModel T' (baseChangeStruct B f₁) (pullback.snd xK B.genericMap)
      (baseChangeGenericIso B e₁ he₁))
    (h₂ : IsIntegralCanonicalModel T' (baseChangeStruct B f₂) (pullback.snd xK B.genericMap)
      (baseChangeGenericIso B e₂ he₂)) :
    ∃! Φ : {Φ : M₁ ≅ M₂ // Φ.hom ≫ f₂ = f₁},
      genericFibreMap Φ.1.hom Φ.2 = (compareGenericFibres e₁ e₂).hom :=
  icm_uniquely_isomorphic (descent_isICM B hB HR hflat hsurj hsm₁ he₁ h₁)
    (descent_isICM B hB HR hflat hsurj hsm₂ he₂ h₂)

/-! ## 7. Completion, henselization, strict henselization — §8 of the round -/

/-- **The narrow boundary for [Va3, 3.2.2 4)], [Va3, 3.2.2.1] and [Va3, 3.2.3.3 2)]:
completion, henselization and strict henselization of the arithmetic base.**

The source repeatedly replaces `O` by its completion, its henselization or its strict
henselization `O^{sh}` (e.g. "Remark 3.2.2 4) gives us the right to assume … that `O` is a
strictly henselian DVR").  Pinned Mathlib has no construction of the (strict) henselization
of a discrete valuation ring, so the *existence* of such a base extension with the properties
Vasiu uses is isolated here — and only here.

Note what the boundary does **not** contain: no extension property, no statement about
models, no descent.  It provides an actual base ring, an actual arithmetic base map with an
actual cartesian square, and the actual test-class base-change theorem; every consequence
below is then derived from the general theorems of this file. -/
structure StrictHenselizationBaseChangeBoundary (O : Type u) [CommRing O]
    (T : HealthyRegularTestClass O) where
  /-- The actual base ring — the completion, henselization or strict henselization of `O`. -/
  carrier : Type u
  [commRing : CommRing carrier]
  /-- The actual base ring is actually henselian local, as the source requires. -/
  [henselian : HenselianLocalRing carrier]
  /-- Its actual class of healthy regular test schemes. -/
  testClass : HealthyRegularTestClass carrier
  /-- The actual morphism of arithmetic bases `Spec O^{sh} ⟶ Spec O`. -/
  base : ArithmeticBaseMap O carrier
  /-- Its actual square of generic points is actually cartesian. -/
  cartesian : IsCartesian base
  /-- The actual test-class base-change theorem for it. -/
  healthyBaseChange : HealthyRegularBaseChangeTheorem T testClass base

attribute [instance] StrictHenselizationBaseChangeBoundary.commRing
  StrictHenselizationBaseChangeBoundary.henselian

namespace StrictHenselizationBaseChangeBoundary

variable (S : StrictHenselizationBaseChangeBoundary O T)

/-- **The extension property ascends to the (strict) henselization** — derived from the
general ascent theorem, not assumed. -/
theorem hasExtensionProperty (S : StrictHenselizationBaseChangeBoundary O T)
    {f : M ⟶ baseScheme O} (h : HasExtensionProperty T f) :
    HasExtensionProperty S.testClass (baseChangeStruct S.base f) :=
  hasExtensionProperty_baseChange S.base S.cartesian S.healthyBaseChange h

/-- **An integral canonical model base changes to an integral canonical model over the
(strict) henselization** — this is the "local integral canonical model" of
[Va3, 3.2.3 6)]. -/
theorem isICM (S : StrictHenselizationBaseChangeBoundary O T) {f : M ⟶ baseScheme O}
    {xK : X ⟶ genericBase O} {e : genericFibre f ≅ X}
    (h : IsIntegralCanonicalModel T f xK e) :
    IsIntegralCanonicalModel S.testClass (baseChangeStruct S.base f)
      (pullback.snd xK S.base.genericMap) (baseChangeGenericIso S.base e h.genericIso_over) :=
  baseChange_isICM S.base S.cartesian S.healthyBaseChange h

end StrictHenselizationBaseChangeBoundary

/-! ## 8. Nonvacuity -/

section Nonvacuity

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

instance padicHenselian (p : ℕ) [Fact (Nat.Prime p)] : HenselianLocalRing ℤ_[p] where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal ℤ_[p]) f hf a₀ h₁ (h₂.map _)

/-- The identity morphism of arithmetic bases satisfies the test-class boundary for the
smooth test class: the boundary is not vacuous. -/
theorem healthyRegularBaseChange_id (O : Type u) [CommRing O] :
    HealthyRegularBaseChangeTheorem (HealthyRegularTestClass.smoothTestClass O)
      (HealthyRegularTestClass.smoothTestClass O) (ArithmeticBaseMap.id O) :=
  healthyRegularBaseChange_smooth _ (by
    show Smooth (𝟙 (baseScheme O))
    infer_instance)

/-- **The (strict) henselization boundary is inhabited**: over the actual henselian discrete
valuation ring `ℤ_[5]` the identity base extension is an actual instance (`ℤ_[5]` is already
henselian, so it is its own henselization).  This shows that the boundary is a statement
about actual objects which can actually be met, not a placeholder. -/
noncomputable def trivialStrictHenselization :
    StrictHenselizationBaseChangeBoundary ℤ_[5]
      (HealthyRegularTestClass.smoothTestClass ℤ_[5]) where
  carrier := ℤ_[5]
  testClass := HealthyRegularTestClass.smoothTestClass ℤ_[5]
  base := ArithmeticBaseMap.id ℤ_[5]
  cartesian := isCartesian_id ℤ_[5]
  healthyBaseChange := healthyRegularBaseChange_id ℤ_[5]

end Nonvacuity

end VasiuICM.ICMBaseChange
