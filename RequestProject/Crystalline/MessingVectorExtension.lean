import RequestProject.Crystalline.UniversalVectorExtensionProperties

/-!
# Messing's vector extensions: fppf exactness and the source-facing class

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: "let `(M, Φ_M, ∇)` be the evaluation
  … of the Frobenius crystal over `V/pV` defined by taking the dual of the Lie
  algebra of **the universal vector extension of the abelian scheme `A` (or of
  the `p`-divisible group of `A`)** (see [Me] and [Fa3])".
* W. Messing, *The crystals associated to Barsotti–Tate groups, with
  applications to abelian schemes*, LNM 264, Ch. I and IV: the universal
  extension `0 → V(G) → E(G) → G → 0` of a Barsotti–Tate group `G` by a vector
  group.

## What this file fixes (round M-CRYS 5C, §§2–3)

`Va3.Dieudonne.VectorExtension` (in
`RequestProject/Crystalline/DieudonneCrystalBoundaries.lean`) is a *categorical*
extension notion: `proj` is required to be an `Epi` in `Over S` and `incl` to
realise the categorical kernel.  A categorical epimorphism of schemes is **not**
an fppf epimorphism, and Messing's exact sequence

```text
0 → V → E(G) → G → 0
```

is a sequence of fppf sheaves: `E(G) → G` is faithfully flat and locally of
finite presentation (an fppf cover), which is what makes the sequence exact in
the sense in which the universal property is used.  This file therefore keeps
the generic categorical notion and adds the strengthened, source-facing one:

```text
CategoricalVectorExtension   :=  Va3.Dieudonne.VectorExtension Vec A
MessingVectorExtension A     :=  the same data, with `Vec = IsVectorGroupLocally`
                                 and `proj` an actual fppf cover
                                 (Flat + Surjective + LocallyOfFinitePresentation)
```

The vector-group class is *not* a parameter: it is the intrinsic
`VasiuICM.IsVectorGroupLocally`, i.e. a group scheme that is Zariski-locally on
the base isomorphic to `V(O^n)`.  This is the finite locally free notion; the
globally free class `VasiuICM.IsVectorGroup` is strictly a special case and is
**not** claimed to be the general Messing notion (round M-CRYS 5C, §3, option
A/C).

## Main declarations

* `Va3.Dieudonne.Messing.IsFppfCoverMorphism` — flat + surjective + locally of
  finite presentation.
* `Va3.Dieudonne.Messing.MessingVectorExtension` — the source-facing extension
  notion.
* `Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension` and
  `isUniversalMessingVectorExtension_unique_iso` — Messing's universal property
  and its (proved) uniqueness.
* `Va3.Dieudonne.Messing.UniversalVectorExtensionTotalSpaceAffine` — the
  isolated affineness boundary, indexed by the actual source extension.
* `Va3.Dieudonne.Messing.MessingUniversalVectorExtensionExistsStatement` — the
  single remaining existence boundary.
* Hostile tests: `flat_of_categorical_upgrade`,
  `surjective_of_categorical_upgrade`,
  `LocallyFreeVectorGroupsAreFree`, `locallyFree_upgrade_iff`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S T : Scheme.{u}}

/-! ## 1. fppf covers -/

/-- **An fppf cover morphism of schemes**: faithfully flat and locally of
finite presentation, in the precise sense of the pinned Mathlib
(`AlgebraicGeometry.Flat`, `AlgebraicGeometry.Surjective`,
`AlgebraicGeometry.LocallyOfFinitePresentation`).

This is the exactness condition Messing's sequence `0 → V → E(G) → G → 0`
satisfies on the right, and it is *strictly stronger information* than the
categorical statement that `proj` is an epimorphism: nothing in this project
derives flatness or surjectivity from `Epi`. -/
def IsFppfCoverMorphism {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  Flat f ∧ Surjective f ∧ LocallyOfFinitePresentation f

/-- An fppf cover morphism is flat. -/
theorem IsFppfCoverMorphism.flat {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : IsFppfCoverMorphism f) : Flat f := h.1

/-- An fppf cover morphism is surjective. -/
theorem IsFppfCoverMorphism.surjective {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : IsFppfCoverMorphism f) : Surjective f := h.2.1

/-- An fppf cover morphism is locally of finite presentation. -/
theorem IsFppfCoverMorphism.locallyOfFinitePresentation {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : IsFppfCoverMorphism f) : LocallyOfFinitePresentation f := h.2.2

/-- A finite locally free morphism (the structural condition on the levels
`G[p^n]` of a `p`-divisible group) is an fppf cover as soon as it is
surjective. -/
theorem IsFppfCoverMorphism.of_finiteLocallyFree {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : IsFiniteLocallyFreeMorphism f) (hs : Surjective f) : IsFppfCoverMorphism f :=
  ⟨h.2.1, hs, h.2.2⟩

/-- **fppf covers are stable under base change** (proved, from the Mathlib
base-change stability of `Flat`, `Surjective` and
`LocallyOfFinitePresentation`).

This is the ingredient a base-change theorem for Messing extensions needs on the
exactness side: if `snd` is the base change of the fppf cover `f` along `g`,
then it is again an fppf cover.  (The remaining ingredient, that the
base-changed projection of a vector extension sits in such a pullback square,
is not proved here.) -/
theorem IsFppfCoverMorphism.of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Z}
    {f : X ⟶ Y} {g : Z ⟶ Y} (h : IsPullback fst snd f g) (hf : IsFppfCoverMorphism f) :
    IsFppfCoverMorphism snd :=
  ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback h hf.flat,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h hf.surjective,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h hf.locallyOfFinitePresentation⟩

/-! ## 2. The source-facing extension notion -/

/-- **The generic categorical vector extension** (unchanged, kept for the
abstract results that are genuinely categorical: transport along an isomorphism,
the universal property, uniqueness).

It is *not* the source-facing notion: `proj_epi` is a categorical epimorphism
condition, which does not imply fppf exactness. -/
abbrev CategoricalVectorExtension (Vec : CommGroupSchemeOver S → Prop)
    (A : CommGroupSchemeOver S) : Type (u + 1) :=
  VectorExtension Vec A

/-- **Messing's vector extension of a commutative group scheme `A`** (LNM 264,
Ch. I and IV; the object Vasiu §5.2.2 takes `Lie` and then the dual of).

The data are those of a categorical vector extension, with two source-facing
strengthenings:

* the kernel is a vector group in the intrinsic, finite **locally free** sense
  `VasiuICM.IsVectorGroupLocally` — no arbitrary predicate
  `Vec : CommGroupSchemeOver S → Prop` occurs;
* `proj : E → A` is an actual **fppf cover**: flat, surjective and locally of
  finite presentation.  This is the exactness Messing's sequence
  `0 → V → E → A → 0` has, and it is not implied by the categorical `Epi`
  condition inherited from the parent structure.

Exactness in the middle is the categorical kernel condition inherited from
`VectorExtension.incl_isKernel`; for an fppf-exact sequence of group schemes
that is the correct statement, since representable functors are fppf
sheaves. -/
structure MessingVectorExtension (A : CommGroupSchemeOver S) extends
    VectorExtension IsVectorGroupLocally A where
  /-- Messing exactness on the right, part 1: `proj` is flat. -/
  proj_flat : Flat proj.left
  /-- Messing exactness on the right, part 2: `proj` is surjective. -/
  proj_surjective : Surjective proj.left
  /-- Messing exactness on the right, part 3: `proj` is locally of finite
  presentation. -/
  proj_locallyOfFinitePresentation : LocallyOfFinitePresentation proj.left

attribute [instance] MessingVectorExtension.proj_flat
  MessingVectorExtension.proj_surjective
  MessingVectorExtension.proj_locallyOfFinitePresentation

namespace MessingVectorExtension

variable {A B : CommGroupSchemeOver S}

/-- The projection of a Messing extension is an actual fppf cover. -/
theorem proj_isFppfCover (X : MessingVectorExtension A) :
    IsFppfCoverMorphism X.proj.left :=
  ⟨X.proj_flat, X.proj_surjective, X.proj_locallyOfFinitePresentation⟩

/-- If the base group is flat over the base scheme, then so is the total
space of a Messing extension.  This is composition of the fppf projection
`E → A` with `A → S`, using the over-category structure equation. -/
theorem totalSpace_flat (X : MessingVectorExtension A) [Flat A.hom] :
    Flat X.E.hom := by
  have hcomp : Flat (X.proj.left ≫ A.hom) := inferInstance
  have hw := Over.w X.proj
  change X.proj.left ≫ A.hom = X.E.hom at hw
  rw [← hw]
  exact hcomp

/-- If the base group is locally of finite presentation over the base, then
so is the total space of a Messing extension. -/
theorem totalSpace_locallyOfFinitePresentation
    (X : MessingVectorExtension A) [LocallyOfFinitePresentation A.hom] :
    LocallyOfFinitePresentation X.E.hom := by
  have hcomp : LocallyOfFinitePresentation (X.proj.left ≫ A.hom) :=
    inferInstance
  have hw := Over.w X.proj
  change X.proj.left ≫ A.hom = X.E.hom at hw
  rw [← hw]
  exact hcomp

/-- If the torsor projection of a Messing extension is smooth and the base
group is smooth over the base scheme, then its total space is smooth over the
base scheme.  Thus, after smoothness has been descended from the tautological
fppf trivialization of `E → A`, no further smoothness hypothesis on `E → S`
is needed. -/
theorem totalSpace_smooth (X : MessingVectorExtension A) [Smooth A.hom]
    [Smooth X.proj.left] : Smooth X.E.hom := by
  have hcomp : Smooth (X.proj.left ≫ A.hom) := inferInstance
  have hw := Over.w X.proj
  change X.proj.left ≫ A.hom = X.E.hom at hw
  rw [← hw]
  exact hcomp

/-- The basic finite-presentation geometry of the total space.  This is useful
for the eventual smoothness argument, but is not by itself enough for
arbitrary Lie base change: smoothness of the vector-group torsor must still be
descended from an fppf trivialization. -/
theorem totalSpace_flat_and_locallyOfFinitePresentation
    (X : MessingVectorExtension A) [Flat A.hom]
    [LocallyOfFinitePresentation A.hom] :
    Flat X.E.hom ∧ LocallyOfFinitePresentation X.E.hom :=
  ⟨X.totalSpace_flat, X.totalSpace_locallyOfFinitePresentation⟩

/-- The kernel of a Messing extension is a vector group in the intrinsic,
finite locally free sense.  (There is no `Vec` parameter to instantiate.) -/
theorem ker_isVectorGroupLocally (X : MessingVectorExtension A) :
    IsVectorGroupLocally X.ker :=
  X.ker_vec

/-- **Building a Messing extension from a categorical one**: the fppf data must
be supplied; they are never inferred from `Epi`. -/
def ofCategorical (X : VectorExtension IsVectorGroupLocally A)
    (h : IsFppfCoverMorphism X.proj.left) : MessingVectorExtension A where
  toVectorExtension := X
  proj_flat := h.flat
  proj_surjective := h.surjective
  proj_locallyOfFinitePresentation := h.locallyOfFinitePresentation

@[simp] lemma ofCategorical_toVectorExtension (X : VectorExtension IsVectorGroupLocally A)
    (h : IsFppfCoverMorphism X.proj.left) :
    (ofCategorical X h).toVectorExtension = X := rfl

/-! ### Scalar base change of Messing extensions -/

variable (X : MessingVectorExtension A) (g : T ⟶ S)

/-- **Base change of a Messing extension, once the vector kernel has been
identified after base change.**

The exact sequence itself needs no new assumption: the base-changed
projection is the pullback of the original projection, hence remains flat,
surjective and locally of finite presentation, and the categorical kernel
property is preserved by the fibre-product argument in
`VectorExtension.baseChangeOf`.  The only explicit datum is the correct
source-side fact that the base-changed kernel is still a finite locally free
vector group. -/
def baseChange
    (hker : IsVectorGroupLocally (X.ker.baseChange g)) :
    MessingVectorExtension (A.baseChange g) := by
  have hflat : Flat (projBaseChange X.toVectorExtension g).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (projBaseChange_isPullback X.toVectorExtension g).flip X.proj_flat
  have hsurj : Surjective (projBaseChange X.toVectorExtension g).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (projBaseChange_isPullback X.toVectorExtension g).flip X.proj_surjective
  have hlfp : LocallyOfFinitePresentation
      (projBaseChange X.toVectorExtension g).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (projBaseChange_isPullback X.toVectorExtension g).flip
        X.proj_locallyOfFinitePresentation
  have hfppf : IsFppfCoverMorphism
      (projBaseChange X.toVectorExtension g).left := ⟨hflat, hsurj, hlfp⟩
  letI : Flat (projBaseChange X.toVectorExtension g).left := hflat
  letI : Surjective (projBaseChange X.toVectorExtension g).left := hsurj
  letI : Epi (projBaseChange X.toVectorExtension g).left :=
    Flat.epi_of_flat_of_surjective _
  have hepi : Epi (projBaseChange X.toVectorExtension g) :=
    Over.epi_of_epi_left _
  exact ofCategorical
    (X.toVectorExtension.baseChangeOf g hker hepi) hfppf

@[simp] theorem baseChange_E
    (hker : IsVectorGroupLocally (X.ker.baseChange g)) :
    (X.baseChange g hker).E = X.E.baseChange g := rfl

@[simp] theorem baseChange_ker
    (hker : IsVectorGroupLocally (X.ker.baseChange g)) :
    (X.baseChange g hker).ker = X.ker.baseChange g := rfl

@[simp] theorem baseChange_proj
    (hker : IsVectorGroupLocally (X.ker.baseChange g)) :
    (X.baseChange g hker).proj = projBaseChange X.toVectorExtension g := rfl

/-! ### Compatibility with the kernels is automatic (round M-CRYS 5D, §14)

The universal property below is stated with morphisms `f : X.E ⟶ Y.E` that are
group homomorphisms *over `A`*, i.e. actual morphisms of extensions on the
right-hand square.  Nothing is said there about the left-hand square, and
nothing needs to be: compatibility with the kernel inclusions is a **theorem**,
because `X.incl ≫ f` is killed by `Y.proj` and `Y.incl` realises `Y.ker` as the
categorical kernel of `Y.proj`. -/

/-- **A homomorphism of Messing extensions over `A` induces a unique map of
kernels** (§14 of round M-CRYS 5D, proved).

If `f : X.E ⟶ Y.E` satisfies `f ≫ Y.proj = X.proj`, then there is a *unique*
`g : X.ker ⟶ Y.ker` with `g ≫ Y.incl = X.incl ≫ f`; that is, the diagram

```text
0 → X.ker → X.E → A → 0
      |g      |f    ‖
0 → Y.ker → Y.E → A → 0
```

commutes on the left automatically.  Hence the universal-property category of
`IsUniversalMessingVectorExtension` really is the category of *morphisms of
extensions*, not merely of total-space homomorphisms over `A`. -/
theorem existsUnique_kerMap (X Y : MessingVectorExtension A)
    (f : X.E.overObj ⟶ Y.E.overObj) (hf : f ≫ Y.proj = X.proj) :
    ∃! g : X.ker.overObj ⟶ Y.ker.overObj, g ≫ Y.incl = X.incl ≫ f :=
  Y.incl_isKernel (X.incl ≫ f) (by rw [Category.assoc, hf, X.comp_trivial])

/-- The induced map of kernels of a homomorphism of Messing extensions over
`A`. -/
noncomputable def kerMap (X Y : MessingVectorExtension A)
    (f : X.E.overObj ⟶ Y.E.overObj) (hf : f ≫ Y.proj = X.proj) :
    X.ker.overObj ⟶ Y.ker.overObj :=
  (X.existsUnique_kerMap Y f hf).choose

@[simp] lemma kerMap_comp_incl (X Y : MessingVectorExtension A)
    (f : X.E.overObj ⟶ Y.E.overObj) (hf : f ≫ Y.proj = X.proj) :
    X.kerMap Y f hf ≫ Y.incl = X.incl ≫ f :=
  (X.existsUnique_kerMap Y f hf).choose_spec.1

end MessingVectorExtension

/-! ## 3. The universal property -/

/-- **Messing's universal property, in the source-facing category.**

`X` is universal if every *Messing* (i.e. fppf-exact, locally-free-kernel)
vector extension of `A` receives a unique homomorphism from the total space of
`X` over `A`.  This is the property Va3 §5.2.2 uses when it forms the crystal
`Lie(E(A))^∨`. -/
def IsUniversalMessingVectorExtension {A : CommGroupSchemeOver S}
    (X : MessingVectorExtension A) : Prop :=
  ∀ Y : MessingVectorExtension A,
    ∃! f : X.E.overObj ⟶ Y.E.overObj, IsMonHom f ∧ f ≫ Y.proj = X.proj

/-- **Uniqueness of the universal Messing vector extension** (proved).

Two universal extensions of the same `A` are canonically isomorphic, by the
standard universal-object argument.  This is what makes the carrier
`D_Messing` an invariant of `A`. -/
theorem isUniversalMessingVectorExtension_unique_iso {A : CommGroupSchemeOver S}
    {X Y : MessingVectorExtension A} (hX : IsUniversalMessingVectorExtension X)
    (hY : IsUniversalMessingVectorExtension Y) :
    ∃ f : X.E.overObj ⟶ Y.E.overObj, ∃ g : Y.E.overObj ⟶ X.E.overObj,
      IsMonHom f ∧ IsMonHom g ∧ f ≫ Y.proj = X.proj ∧ g ≫ X.proj = Y.proj ∧
        f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  obtain ⟨f, ⟨hfmon, hf⟩, huf⟩ := hX Y
  obtain ⟨g, ⟨hgmon, hg⟩, hug⟩ := hY X
  refine ⟨f, g, hfmon, hgmon, hf, hg, ?_, ?_⟩
  · obtain ⟨_, _, hu⟩ := hX X
    rw [hu (f ≫ g) ⟨by haveI := hfmon; haveI := hgmon; infer_instance, by
      rw [Category.assoc, hg, hf]⟩,
      hu (𝟙 _) ⟨inferInstance, Category.id_comp _⟩]
  · obtain ⟨_, _, hu⟩ := hY Y
    rw [hu (g ≫ f) ⟨by haveI := hfmon; haveI := hgmon; infer_instance, by
      rw [Category.assoc, hf, hg]⟩,
      hu (𝟙 _) ⟨inferInstance, Category.id_comp _⟩]

/-- Universality is invariant under an isomorphism of total spaces compatible
with the projections to the fixed quotient group scheme. -/
theorem IsUniversalMessingVectorExtension.of_iso {A : CommGroupSchemeOver S}
    {X Y : MessingVectorExtension A} (f : X.E.overObj ⟶ Y.E.overObj)
    (hfmon : IsMonHom f) (hfA : f ≫ Y.proj = X.proj) [IsIso f]
    (hY : IsUniversalMessingVectorExtension Y) :
    IsUniversalMessingVectorExtension X := by
  intro Z
  obtain ⟨g, ⟨hgmon, hgA⟩, hug⟩ := hY Z
  refine ⟨f ≫ g, ⟨by haveI := hfmon; haveI := hgmon; infer_instance, by
    rw [Category.assoc, hgA, hfA]⟩, ?_⟩
  intro q hq
  have hinvmon : IsMonHom (inv f) := by
    haveI := hfmon
    have h : IsMonHom (asIso f).inv := inferInstance
    exact h
  have hinvA : inv f ≫ X.proj = Y.proj := by
    rw [IsIso.inv_comp_eq, hfA]
  have hu : inv f ≫ q = g := hug (inv f ≫ q) ⟨by
    haveI := hinvmon
    haveI := hq.1
    infer_instance, by rw [Category.assoc, hq.2, hinvA]⟩
  rw [← hu, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- **The canonical total-space isomorphism between two universal Messing
extensions.**  This packages the standard universal-object argument as the
actual group-scheme isomorphism used by base-change comparisons. -/
noncomputable def universalTotalSpaceIso {A : CommGroupSchemeOver S}
    {X Y : MessingVectorExtension A}
    (hX : IsUniversalMessingVectorExtension X)
    (hY : IsUniversalMessingVectorExtension Y) :
    GroupSchemeIsoOver X.E Y.E := by
  let f : X.E.overObj ⟶ Y.E.overObj := (hX Y).choose
  let g : Y.E.overObj ⟶ X.E.overObj := (hY X).choose
  have hf : IsMonHom f := (hX Y).choose_spec.1.1
  have hg : IsMonHom g := (hY X).choose_spec.1.1
  have hfg : f ≫ g = 𝟙 X.E.overObj := by
    apply (hX X).unique
    exact ⟨by haveI := hf; haveI := hg; infer_instance, by
      rw [Category.assoc, (hY X).choose_spec.1.2, (hX Y).choose_spec.1.2]⟩
    exact ⟨inferInstance, Category.id_comp _⟩
  have hgf : g ≫ f = 𝟙 Y.E.overObj := by
    apply (hY Y).unique
    exact ⟨by haveI := hg; haveI := hf; infer_instance, by
      rw [Category.assoc, (hX Y).choose_spec.1.2, (hY X).choose_spec.1.2]⟩
    exact ⟨inferInstance, Category.id_comp _⟩
  exact
    { toGroupSchemeHomOver :=
        letI := hf
        GroupSchemeHomOver.ofOverHom f
      isIso_toHom := ⟨g.left, congrArg CommaMorphism.left hfg,
        congrArg CommaMorphism.left hgf⟩ }

/-- **Boundary (existence of Messing's universal vector extension).**

For an actual commutative group scheme `A` over `S` there is an fppf-exact
vector extension with locally free kernel which is universal (Messing, LNM 264,
Ch. IV).  This is the *single* remaining existence boundary of the source-facing
path; it is not proved here and nothing assumes it.

Unlike the earlier `Va3.Dieudonne.UniversalVectorExtensionExistsStatement`, the
statement has no `Vec` parameter, so it cannot be trivialised by choosing a
convenient class of "vectorial" group schemes. -/
def MessingUniversalVectorExtensionExistsStatement (A : CommGroupSchemeOver S) : Prop :=
  ∃ X : MessingVectorExtension A, IsUniversalMessingVectorExtension X

/-! ## 4. The RETRACTED affineness boundary (round M-CRYS 5D, §§1, 12)

The predicate below is **retracted as a source requirement**.  Round M-CRYS 5C
required it wherever the carrier `D_Messing` was formed, because the `Lie` then
available (`Va3.Lie.lieOfAffine`) was computed from the *global sections* of
the total space.  That was source-incorrect for the route Vasiu §5.2.2 actually
takes: the universal vector extension of a positive-dimensional abelian scheme
is not an affine group scheme (in characteristic zero it is anti-affine), so no
correct formalisation may demand that its total space be affine.

Since round M-CRYS 5D the carrier is built from the intrinsic
`Va3.Lie.LieTangent` (dual numbers at the identity section), which needs no
affineness, and neither `Va3.Dieudonne.Messing.dMessing` nor
`Va3.Dieudonne.Messing.MessingCarrierExistsStatement` mentions the predicate
below.  It is kept only as an *optional* property, useful for affine examples
such as the finite levels `G[p^n]` of a `p`-divisible group, where it is a
theorem (`Va3.Lie.isAffine_of_isFiniteLocallyFree`). -/

/-- **Optional (retracted as a source requirement): affineness of the total
space of a vector extension.**

Not required by anything on the source-facing path; see the section note. -/
def UniversalVectorExtensionTotalSpaceAffine {R : CommRingCat.{u}}
    {A : CommGroupSchemeOver (Spec R)} (X : MessingVectorExtension A) : Prop :=
  IsAffine X.E.carrier

/-! ## 5. Hostile tests (round M-CRYS 5C, §9) -/

/-- **Hostile test (C), flatness.**  A categorical vector extension cannot be
promoted to a Messing extension for free: any function that upgrades every
categorical extension to a Messing extension *with the same underlying data*
would prove that the projection of **every** categorical vector extension is
flat — a statement this project does not have, and which is false in general
(a categorical epimorphism of schemes need not be flat).

Consequently no `instance`, `def` or `coe` may silently supply the fppf
exactness of a Messing extension. -/
theorem flat_of_categorical_upgrade
    (F : ∀ A : CommGroupSchemeOver S, VectorExtension IsVectorGroupLocally A →
      MessingVectorExtension A)
    (hF : ∀ (A : CommGroupSchemeOver S) (X : VectorExtension IsVectorGroupLocally A),
      (F A X).toVectorExtension = X)
    (A : CommGroupSchemeOver S) (X : VectorExtension IsVectorGroupLocally A) :
    Flat X.proj.left := by
  have h := (F A X).proj_flat
  rw [hF A X] at h
  exact h

/-- **Hostile test (C), surjectivity.**  The same argument for surjectivity: a
free upgrade would prove that the projection of every categorical vector
extension is surjective on points. -/
theorem surjective_of_categorical_upgrade
    (F : ∀ A : CommGroupSchemeOver S, VectorExtension IsVectorGroupLocally A →
      MessingVectorExtension A)
    (hF : ∀ (A : CommGroupSchemeOver S) (X : VectorExtension IsVectorGroupLocally A),
      (F A X).toVectorExtension = X)
    (A : CommGroupSchemeOver S) (X : VectorExtension IsVectorGroupLocally A) :
    Surjective X.proj.left := by
  have h := (F A X).proj_surjective
  rw [hF A X] at h
  exact h

/-- **The unproved statement separating globally free from locally free vector
groups.**

Over an arbitrary base a finite locally free module need not be free, so a
locally free vector group need not be isomorphic to `V(O_S^n)`.  This
proposition says that over `S` the two intrinsic classes coincide; it is **not**
proved anywhere in this project and nothing consumes it. -/
def LocallyFreeVectorGroupsAreFree (S : Scheme.{u}) : Prop :=
  ∀ G : CommGroupSchemeOver S, IsVectorGroupLocally G → IsVectorGroup G

/-- **Hostile test (D).**  Identifying the source-facing (locally free) class of
vector groups with the globally free class over an arbitrary base is *exactly*
the unproved statement `LocallyFreeVectorGroupsAreFree`.  Only the trivial
direction (`IsVectorGroup → IsVectorGroupLocally`,
`VasiuICM.IsVectorGroup.isVectorGroupLocally`) is available. -/
theorem locallyFree_upgrade_iff :
    (∀ G : CommGroupSchemeOver S, IsVectorGroupLocally G → IsVectorGroup G)
      ↔ LocallyFreeVectorGroupsAreFree S :=
  Iff.rfl

/-- The available direction: a globally free vector group is locally free, so
every extension by `V(O_S^n)` is in particular a candidate source-facing
extension. -/
theorem isVectorGroupLocally_of_isVectorGroup {G : CommGroupSchemeOver S}
    (hG : IsVectorGroup G) : IsVectorGroupLocally G :=
  hG.isVectorGroupLocally

end Messing
end Dieudonne
end Va3
