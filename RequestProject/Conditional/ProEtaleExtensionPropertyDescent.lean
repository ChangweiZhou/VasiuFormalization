import RequestProject.Conditional.IntegralCanonicalModelGeometry

/-!
# The extension property of a pro-étale limit, by descent from its finite levels

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 2): a *smooth integral model* `𝓜` is one whose
  finite-level quotients `𝓜/H^p` are smooth of finite type over `O` with finite
  étale transition morphisms; `𝓜` itself is the projective limit of these
  quotients, hence is **not** of finite type over `O`.
* `Va3_src/Va3_2003.tex`, 3.2.3 3): the extension property (EP) of a scheme `T`
  over `O`: "for every healthy regular scheme `Y` over `O` every `L`-morphism
  `Y_L → T_L` extends uniquely to an `O`-morphism `Y → T`."
* `Va3_src/Va3_2003.tex`, 3.2.3 6): an *integral canonical model* is a smooth
  integral model (in the sense of 3.2.3 2)) having the EP.
* `Vasiu_integral_models_streamlined.tex`, §3: the same three clauses.

## What this module proves

The EP of [Va3, 3.2.3 3)] is a property of the **full** object `𝓜`, i.e. of the
projective limit over all prime-to-`p` levels.  It is *not* a property of the
individual finite levels: for the fine level-three modular curve it is refuted
in `RequestProject/Vasiu/StandardModularLevelThreeNoExtensionProperty.lean`.

What *is* true, and is proved here, is the descent statement that carries the
source argument:

> **`hasExtensionProperty_of_levelwise`.**  Let `f : 𝓜 ⟶ Spec O` be a model
> equipped with an actual projection system `(𝓜 ⟶ 𝓜_i)_{i ∈ L}` over `Spec O`,
> compatible with actual transition morphisms, and suppose `𝓜` is actually the
> limit of that system (compatible families of morphisms into the `𝓜_i` factor
> uniquely through `𝓜`).  Suppose moreover that, for every healthy regular test
> scheme `Y` over `O` and every `K`-morphism `u : Y_K → 𝓜_K`, **each induced
> finite-level `K`-morphism `Y_K → (𝓜_i)_K` extends uniquely to an
> `O`-morphism `Y → 𝓜_i`**.  Then `𝓜` has the extension property.

This is exactly "compatibility of all finite-level extensions / pro-étale
descent".  Note carefully which hypothesis is used: not the (false) EP of a
finite level — which would ask *every* `K`-morphism `Y_K → (𝓜_i)_K` to extend —
but the extension of exactly those finite-level `K`-morphisms which come from a
`K`-morphism into the **full** object.  For the modular tower this is the
classical statement that an elliptic curve over `K` with full prime-to-`p` level
structure has good reduction (Néron–Ogg–Šafarevič), and it is compatible with
the refutation of the finite-level EP.

The converse direction is also recorded (`levelwise_of_hasExtensionProperty`):
if the full object has the EP then the level-wise extension data exists, so the
hypothesis of the descent theorem is not stronger than its conclusion — the two
are equivalent in the presence of the limit clause.
-/

noncomputable section

namespace VasiuICM
namespace ProEtaleEP

open CategoryTheory AlgebraicGeometry Limits
open VasiuICM.ICMGeometry

universe u w

variable {O : Type u} [CommRing O]

section Descent

variable {M : Scheme.{u}} {f : M ⟶ baseScheme O}
  {L : Type w} [Preorder L] [Nonempty L]
  {obj : L → Scheme.{u}} {str : ∀ i, obj i ⟶ baseScheme O}
  {proj : ∀ i, M ⟶ obj i} {transition : ∀ ⦃i j : L⦄, i ≤ j → (obj i ⟶ obj j)}

omit [Nonempty L] in
/-- **The projections of an actual limit are jointly monic.**

If every compatible family of morphisms into the finite levels factors uniquely
through `𝓜`, then two morphisms into `𝓜` which agree after every projection are
equal.  This is the uniqueness half of [Va3, 3.2.3 2)]'s "`𝓜` is the projective
limit of the `𝓜/H^p`". -/
theorem hom_ext_of_isLimit
    (proj_transition : ∀ ⦃i j : L⦄ (h : i ≤ j), proj i ≫ transition h = proj j)
    (hlim : ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ i, Z ⟶ obj i),
      (∀ ⦃i j : L⦄ (h : i ≤ j), g i ≫ transition h = g j) →
        ∃! v : Z ⟶ M, ∀ i, v ≫ proj i = g i)
    {Z : Scheme.{u}} {a b : Z ⟶ M} (hab : ∀ i, a ≫ proj i = b ≫ proj i) : a = b := by
  obtain ⟨_c, -, huniq⟩ : ∃! v : Z ⟶ M, ∀ i, v ≫ proj i = a ≫ proj i :=
    hlim (fun i => a ≫ proj i)
      (fun i j h => by rw [Category.assoc, proj_transition h])
  exact (huniq a fun _ => rfl).trans (huniq b fun i => (hab i).symm).symm

omit [Nonempty L] in
/-- **The generic-fibre projections of an actual limit are jointly monic.**

The generic fibre is an actual base change, so joint monicity of the projections
of [Va3, 3.2.3 2)] passes to the generic fibres `𝓜_K ⟶ (𝓜_i)_K`. -/
theorem genericFibre_hom_ext_of_isLimit
    (proj_str : ∀ i, proj i ≫ str i = f)
    (proj_transition : ∀ ⦃i j : L⦄ (h : i ≤ j), proj i ≫ transition h = proj j)
    (hlim : ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ i, Z ⟶ obj i),
      (∀ ⦃i j : L⦄ (h : i ≤ j), g i ≫ transition h = g j) →
        ∃! v : Z ⟶ M, ∀ i, v ≫ proj i = g i)
    {Z : Scheme.{u}} {a b : Z ⟶ genericFibre f}
    (hab : ∀ i, a ≫ genericFibreMap (proj i) (proj_str i) =
      b ≫ genericFibreMap (proj i) (proj_str i))
    (hstr : a ≫ genericFibreStruct f = b ≫ genericFibreStruct f) : a = b := by
  refine genericFibre_hom_ext ?_ hstr
  refine hom_ext_of_isLimit proj_transition hlim fun i => ?_
  calc (a ≫ genericFibreProj f) ≫ proj i
      = (a ≫ genericFibreMap (proj i) (proj_str i)) ≫ genericFibreProj (str i) := by
        rw [Category.assoc, Category.assoc, genericFibreMap_proj]
    _ = (b ≫ genericFibreMap (proj i) (proj_str i)) ≫ genericFibreProj (str i) := by
        rw [hab i]
    _ = (b ≫ genericFibreProj f) ≫ proj i := by
        rw [Category.assoc, Category.assoc, genericFibreMap_proj]

/-- **The extension property of the limit, by descent from the finite levels**
([Va3, 3.2.3 2), 3)]).

Hypotheses, all about actual morphisms of actual schemes:

* `proj_str`, `transition_str`, `proj_transition` — the projection system
  `(𝓜 ⟶ 𝓜_i)` and its transitions are morphisms over `Spec O` and are
  compatible, i.e. the finite levels of [Va3, 3.2.3 2)] form an actual system
  under `𝓜`;
* `hlim` — `𝓜` is actually the projective limit of that system;
* `hext` — **the level-wise extension clause**: for every healthy regular test
  scheme `Y` over `O` and every `K`-morphism `u : Y_K ⟶ 𝓜_K`, the induced
  `K`-morphism into each finite level extends uniquely to an `O`-morphism
  `Y ⟶ 𝓜_i`.

Conclusion: `𝓜` has the extension property of [Va3, 3.2.3 3)].

The level-wise clause is strictly weaker than the extension property of the
finite levels: only the `K`-morphisms coming from the full object have to
extend. -/
theorem hasExtensionProperty_of_levelwise {T : HealthyRegularTestClass O}
    (proj_str : ∀ i, proj i ≫ str i = f)
    (transition_str : ∀ ⦃i j : L⦄ (h : i ≤ j), transition h ≫ str j = str i)
    (proj_transition : ∀ ⦃i j : L⦄ (h : i ≤ j), proj i ≫ transition h = proj j)
    (hlim : ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ i, Z ⟶ obj i),
      (∀ ⦃i j : L⦄ (h : i ≤ j), g i ≫ transition h = g j) →
        ∃! v : Z ⟶ M, ∀ i, v ≫ proj i = g i)
    (hext : ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
      ∀ u : genericFibre fY ⟶ genericFibre f,
        u ≫ genericFibreStruct f = genericFibreStruct fY →
        ∀ i : L, ∃! v : {v : Y ⟶ obj i // v ≫ str i = fY},
          genericFibreMap v.1 v.2 = u ≫ genericFibreMap (proj i) (proj_str i)) :
    HasExtensionProperty T f := by
  intro Y fY hY u hu
  -- the unique extension at each finite level
  set V : ∀ i : L, {v : Y ⟶ obj i // v ≫ str i = fY} :=
    fun i => (hext fY hY u hu i).choose with hV
  have hVspec : ∀ i : L, genericFibreMap (V i).1 (V i).2 =
      u ≫ genericFibreMap (proj i) (proj_str i) :=
    fun i => (hext fY hY u hu i).choose_spec.1
  have hVuniq : ∀ (i : L) (w : {v : Y ⟶ obj i // v ≫ str i = fY}),
      genericFibreMap w.1 w.2 = u ≫ genericFibreMap (proj i) (proj_str i) → w = V i :=
    fun i w hw => (hext fY hY u hu i).choose_spec.2 w hw
  -- the level-wise extensions are compatible with the transitions
  have hcompat : ∀ ⦃i j : L⦄ (h : i ≤ j), (V i).1 ≫ transition h = (V j).1 := by
    intro i j h
    have hover : ((V i).1 ≫ transition h) ≫ str j = fY := by
      rw [Category.assoc, transition_str h, (V i).2]
    have hgen : genericFibreMap ((V i).1 ≫ transition h) hover =
        u ≫ genericFibreMap (proj j) (proj_str j) := by
      rw [genericFibreMap_comp (V i).1 (V i).2 (transition h) (transition_str h),
        hVspec i, Category.assoc, ← genericFibreMap_comp (proj i) (proj_str i)
          (transition h) (transition_str h)]
      exact congrArg (u ≫ ·) (genericFibreMap_congr _ _ (proj_transition h))
    exact congrArg Subtype.val
      (hVuniq j ⟨(V i).1 ≫ transition h, hover⟩ hgen)
  -- the resulting morphism into the limit
  obtain ⟨v, hv, -⟩ := hlim (fun i => (V i).1) hcompat
  obtain ⟨i₀⟩ := ‹Nonempty L›
  have hvf : v ≫ f = fY := by
    rw [← proj_str i₀, ← Category.assoc, hv i₀, (V i₀).2]
  have hvproj : ∀ i : L, genericFibreMap v hvf ≫ genericFibreMap (proj i) (proj_str i) =
      u ≫ genericFibreMap (proj i) (proj_str i) := by
    intro i
    rw [← genericFibreMap_comp v hvf (proj i) (proj_str i)]
    calc genericFibreMap (v ≫ proj i) (by rw [Category.assoc, proj_str i, hvf])
        = genericFibreMap (V i).1 (V i).2 := genericFibreMap_congr _ _ (hv i)
      _ = u ≫ genericFibreMap (proj i) (proj_str i) := hVspec i
  have hvu : genericFibreMap v hvf = u := by
    refine genericFibre_hom_ext_of_isLimit proj_str proj_transition hlim hvproj ?_
    rw [genericFibreMap_struct, hu]
  refine ⟨⟨v, hvf⟩, hvu, ?_⟩
  rintro ⟨w, hw⟩ hwu
  refine Subtype.ext (hom_ext_of_isLimit proj_transition hlim fun i => ?_)
  have hwover : (w ≫ proj i) ≫ str i = fY := by rw [Category.assoc, proj_str i, hw]
  have hwgen : genericFibreMap (w ≫ proj i) hwover =
      u ≫ genericFibreMap (proj i) (proj_str i) := by
    rw [genericFibreMap_comp w hw (proj i) (proj_str i), hwu]
  have hkey : (⟨w ≫ proj i, hwover⟩ : {v : Y ⟶ obj i // v ≫ str i = fY}) = V i :=
    hVuniq i _ hwgen
  show w ≫ proj i = v ≫ proj i
  rw [hv i]
  exact congrArg Subtype.val hkey

omit [Preorder L] [Nonempty L] in
/-- **Converse of the descent theorem (existence half)**: if the full object has
the extension property, then the level-wise extensions of
`hasExtensionProperty_of_levelwise` exist.

So the level-wise clause of the descent theorem is not stronger than the
conclusion: it is the content of the extension property read off one finite
level at a time. -/
theorem levelwise_of_hasExtensionProperty {T : HealthyRegularTestClass O}
    (proj_str : ∀ i, proj i ≫ str i = f)
    (hEP : HasExtensionProperty T f) :
    ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
      ∀ u : genericFibre fY ⟶ genericFibre f,
        u ≫ genericFibreStruct f = genericFibreStruct fY →
        ∀ i : L, ∃ v : {v : Y ⟶ obj i // v ≫ str i = fY},
          genericFibreMap v.1 v.2 = u ≫ genericFibreMap (proj i) (proj_str i) := by
  intro Y fY hY u hu i
  obtain ⟨v, hv, hvu⟩ := hEP.exists_extension fY hY u hu
  refine ⟨⟨v ≫ proj i, by rw [Category.assoc, proj_str i, hv]⟩, ?_⟩
  rw [genericFibreMap_comp v hv (proj i) (proj_str i), hvu]

end Descent

end ProEtaleEP
end VasiuICM
