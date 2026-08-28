import RequestProject.Crystalline.MessingVectorExtension

/-!
# Classification of vector extensions: `Ext(A, V(-))` as an actual functor

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I: the category of extensions of a
  commutative group scheme `A` by a vector group, morphisms of extensions, the
  Baer sum, the pushout of an extension along a linear map of vector groups,
  and the classifying functor `W ↦ Ext(A, W)` in the vector-group variable;
  the universal extension is the object representing that functor.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I and IV: the universal extension `0 → V(K) → E(A) → A → 0`.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: the crystal is the dual of the Lie
  algebra of the universal vector extension of the abelian scheme `A`.

## What this file does (round M-CRYS 6C)

Round M-CRYS 6B left exactly one source-facing existence boundary, namely

```text
∀ A, ∃ X : MessingVectorExtension A, IsUniversalMessingVectorExtension X.
```

Mazur–Messing do not prove that statement directly: they classify the vector
extensions of `A` with a *fixed* kernel, make the classification functorial in
the vector group by **pushout**, and then prove that the resulting functor is
**representable**; the universal extension is the universal object of that
representation.  This file formalises that categorical reduction:

1. `vectorGroupOn n S = V(O_S^n)` is the already-constructed vector group and
   `VectorGroupHom n m S` is the *actual* category of linear maps between
   vector groups (homomorphisms of group schemes over `S`; no module-category
   surrogate is introduced).  The index types are **finite**, i.e. the module
   category used here is that of finite *free* modules — see the module note
   in §1 on why the finite locally free case is not silently claimed.
2. `VectorExtensionBy A n` — an actual Messing vector extension of `A`
   *together with an actual isomorphism of group schemes* between its kernel
   and `V(O_S^n)`.  The identification is group-scheme data, never an equality
   of ranks.
3. `IsMorphismOver φ X Y f` — a morphism of extensions lying over the linear
   map `φ` of the kernels: a homomorphism of total spaces over `A` whose
   induced map of kernels (which is automatic, `MessingVectorExtension.kerMap`)
   is `φ` under the identifications.  `IsoBy` is the groupoid-level isomorphism
   relation and `ExtVecClass A n` its actual quotient.
4. `IsExtensionPushout φ X Y u` — the pushout of an extension along a linear map
   of vector groups, stated by its universal property; uniqueness up to
   isomorphism of extensions is **proved**, existence is isolated as the single
   scheme-theoretic boundary `VectorExtensionPushoutRepresentability`.
5. `ExtVecMap` — the classifying functor `n ↦ ExtVecClass A n`, with identity
   and composition **proved**.
6. `ExtVecRepresentation` / `VectorExtensionFunctorRepresentedBy` and the two
   implications relating representability to the universal Messing extension.

Nothing here uses a dual abelian scheme, `Pic⁰`, coherent cohomology or the
`Hom`-into-Witt candidate.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace VasiuICM

variable {S : Scheme.{u}} {G H K : CommGroupSchemeOver S}

/-- Two homomorphisms of group schemes over `S` are equal as soon as the
underlying morphisms of carriers are (the remaining fields are propositions). -/
theorem GroupSchemeHomOver.ext_toHom {f g : GroupSchemeHomOver G H}
    (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; subst h; rfl

@[simp] lemma GroupSchemeHomOver.comp_toHom (f : GroupSchemeHomOver G H)
    (g : GroupSchemeHomOver H K) : (f.comp g).toHom = f.toHom ≫ g.toHom := rfl

@[simp] lemma GroupSchemeHomOver.id_toHom (G : CommGroupSchemeOver S) :
    (GroupSchemeHomOver.id G).toHom = 𝟙 _ := rfl

theorem GroupSchemeHomOver.id_comp (f : GroupSchemeHomOver G H) :
    (GroupSchemeHomOver.id G).comp f = f :=
  ext_toHom (by simp)

theorem GroupSchemeHomOver.comp_id (f : GroupSchemeHomOver G H) :
    f.comp (GroupSchemeHomOver.id H) = f :=
  ext_toHom (by simp)

theorem GroupSchemeHomOver.comp_assoc {L : CommGroupSchemeOver S}
    (f : GroupSchemeHomOver G H) (g : GroupSchemeHomOver H K)
    (h : GroupSchemeHomOver K L) : (f.comp g).comp h = f.comp (g.comp h) :=
  ext_toHom (by simp)

@[simp] lemma GroupSchemeHomOver.overHom_id (G : CommGroupSchemeOver S) :
    (GroupSchemeHomOver.id G).overHom = 𝟙 G.overObj := by
  apply Over.OverMorphism.ext; rfl

@[simp] lemma GroupSchemeHomOver.overHom_comp (f : GroupSchemeHomOver G H)
    (g : GroupSchemeHomOver H K) : (f.comp g).overHom = f.overHom ≫ g.overHom := by
  apply Over.OverMorphism.ext; rfl

end VasiuICM

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}}

/-! ## 1. The vector-group category

**Which module category?**  The vector groups actually constructed in this
project are `VasiuICM.VectorGroup.affineSpaceGroup n S = 𝔸(n; S) = V(O_S^n)`
for an index type `n`; for `n` finite this is the vector group of a finite
**free** module.  That is the smallest category in which the classification
below can be stated with actual objects, and it is the one used here: no
`V(M)` for a general finite projective or finite locally free module `M` exists
in the project, and the source-facing kernel class
`VasiuICM.IsVectorGroupLocally` is *not* silently identified with the free one
(`Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree` remains the unproved
statement measuring the difference, and it appears explicitly as a hypothesis
wherever the general Messing category is entered).

The morphisms are the *actual* homomorphisms of group schemes over `S`: no
matrix surrogate and no module-category surrogate is used. -/

/-- **The vector group `V(O_S^n)`** of a finite free module, as an actual
commutative group scheme over `S` (Mazur–Messing I: the extensions considered
are extensions by vector groups). -/
abbrev vectorGroupOn (n : Type u) (S : Scheme.{u}) : CommGroupSchemeOver S :=
  VectorGroup.affineSpaceGroup n S

/-- **A linear map of vector groups**, i.e. an actual homomorphism of group
schemes `V(O_S^n) ⟶ V(O_S^m)` over `S`.  This is the variable of the
classifying functor of Mazur–Messing I (covariant: a linear map of the kernel
vector groups pushes an extension forward). -/
abbrev VectorGroupHom (n m : Type u) (S : Scheme.{u}) : Type u :=
  GroupSchemeHomOver (vectorGroupOn n S) (vectorGroupOn m S)

/-! ## 2. Extensions with a fixed kernel vector group -/

/-- **A vector extension of `A` with kernel identified with `V(O_S^n)`**
(Mazur–Messing I: the objects of the category `Ext(A, V)` for a fixed vector
group `V`).

The datum is an actual `MessingVectorExtension` (fppf-exact, locally free
kernel) *plus an actual isomorphism of group schemes over `S`* between its
kernel and `V(O_S^n)`.  The identification is genuine group-scheme data: it is
not an equality of ranks, and it is not a mere existence statement. -/
structure VectorExtensionBy (A : CommGroupSchemeOver S) (n : Type u) [Finite n] where
  /-- The underlying actual Messing vector extension of `A`. -/
  toMessingVectorExtension : MessingVectorExtension A
  /-- The identification of its kernel with the vector group `V(O_S^n)`, as an
  actual isomorphism of group schemes over `S`. -/
  kerIso : GroupSchemeIsoOver toMessingVectorExtension.ker (vectorGroupOn n S)

namespace VectorExtensionBy

variable {A : CommGroupSchemeOver S} {n m l : Type u} [Finite n] [Finite m] [Finite l]

/-- The total space of the extension. -/
abbrev E (X : VectorExtensionBy A n) : CommGroupSchemeOver S :=
  X.toMessingVectorExtension.E

/-- The kernel group scheme of the extension. -/
abbrev ker (X : VectorExtensionBy A n) : CommGroupSchemeOver S :=
  X.toMessingVectorExtension.ker

/-- The projection `E → A` of the extension. -/
abbrev proj (X : VectorExtensionBy A n) : X.E.overObj ⟶ A.overObj :=
  X.toMessingVectorExtension.proj

/-- The kernel inclusion of the extension. -/
abbrev incl (X : VectorExtensionBy A n) : X.ker.overObj ⟶ X.E.overObj :=
  X.toMessingVectorExtension.incl

end VectorExtensionBy

/-! ### The induced map of kernels is functorial

`MessingVectorExtension.kerMap` (round M-CRYS 5D, §14) already shows that a
homomorphism of total spaces over `A` induces a *unique* compatible map of
kernels.  The next two lemmas record that this assignment is functorial; they
are what make the morphisms below composable. -/

variable {A : CommGroupSchemeOver S}

/-- Uniqueness characterisation of the induced map of kernels. -/
theorem MessingVectorExtension.kerMap_eq {X Y : MessingVectorExtension A}
    (f : X.E.overObj ⟶ Y.E.overObj) (hf : f ≫ Y.proj = X.proj)
    (g : X.ker.overObj ⟶ Y.ker.overObj) (hg : g ≫ Y.incl = X.incl ≫ f) :
    X.kerMap Y f hf = g :=
  (X.existsUnique_kerMap Y f hf).unique (X.kerMap_comp_incl Y f hf) hg

/-- The induced map of kernels of the identity is the identity. -/
@[simp] theorem MessingVectorExtension.kerMap_id (X : MessingVectorExtension A) :
    X.kerMap X (𝟙 _) (Category.id_comp _) = 𝟙 _ :=
  MessingVectorExtension.kerMap_eq _ _ _ (by simp)

/-- The induced map of kernels of a composite is the composite of the induced
maps. -/
theorem MessingVectorExtension.kerMap_comp {X Y Z : MessingVectorExtension A}
    (f : X.E.overObj ⟶ Y.E.overObj) (hf : f ≫ Y.proj = X.proj)
    (g : Y.E.overObj ⟶ Z.E.overObj) (hg : g ≫ Z.proj = Y.proj) :
    X.kerMap Z (f ≫ g) (by rw [Category.assoc, hg, hf]) = X.kerMap Y f hf ≫ Y.kerMap Z g hg :=
  MessingVectorExtension.kerMap_eq _ _ _ (by
    rw [Category.assoc, Y.kerMap_comp_incl Z g hg, ← Category.assoc,
      X.kerMap_comp_incl Y f hf, Category.assoc])

/-! ## 3. Morphisms of extensions over a linear map of vector groups -/

variable {n m l : Type u} [Finite n] [Finite m] [Finite l]

/-- **A morphism of vector extensions lying over the linear map `φ`**
(Mazur–Messing I: a morphism of extensions is a homomorphism of the total
spaces commuting with the projection to `A` and inducing a prescribed map of
the kernels).

Concretely: `f` is a homomorphism of group schemes, it commutes with the
projections to `A`, and the *automatically induced* map of kernels
(`MessingVectorExtension.kerMap`) is `φ` under the two kernel
identifications. -/
def IsMorphismOver (φ : VectorGroupHom n m S) (X : VectorExtensionBy A n)
    (Y : VectorExtensionBy A m) (f : X.E.overObj ⟶ Y.E.overObj) : Prop :=
  IsMonHom f ∧ ∃ hA : f ≫ Y.proj = X.proj,
    X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f hA ≫ Y.kerIso.overHom
      = X.kerIso.overHom ≫ φ.overHom

theorem IsMorphismOver.isMonHom {φ : VectorGroupHom n m S} {X : VectorExtensionBy A n}
    {Y : VectorExtensionBy A m} {f : X.E.overObj ⟶ Y.E.overObj}
    (h : IsMorphismOver φ X Y f) : IsMonHom f := h.1

theorem IsMorphismOver.over_A {φ : VectorGroupHom n m S} {X : VectorExtensionBy A n}
    {Y : VectorExtensionBy A m} {f : X.E.overObj ⟶ Y.E.overObj}
    (h : IsMorphismOver φ X Y f) : f ≫ Y.proj = X.proj := h.2.choose

theorem IsMorphismOver.ker_compat {φ : VectorGroupHom n m S} {X : VectorExtensionBy A n}
    {Y : VectorExtensionBy A m} {f : X.E.overObj ⟶ Y.E.overObj}
    (h : IsMorphismOver φ X Y f) :
    X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f h.over_A ≫ Y.kerIso.overHom
      = X.kerIso.overHom ≫ φ.overHom := h.2.choose_spec

/-- The identity is a morphism of extensions over the identity linear map. -/
theorem isMorphismOver_id (X : VectorExtensionBy A n) :
    IsMorphismOver (GroupSchemeHomOver.id (vectorGroupOn n S)) X X (𝟙 _) := by
  refine ⟨inferInstance, Category.id_comp _, ?_⟩
  rw [MessingVectorExtension.kerMap_id]
  simp

/-- **Morphisms of extensions compose**, over the composite of the linear maps
of the kernels. -/
theorem IsMorphismOver.comp {φ : VectorGroupHom n m S} {ψ : VectorGroupHom m l S}
    {X : VectorExtensionBy A n} {Y : VectorExtensionBy A m} {Z : VectorExtensionBy A l}
    {f : X.E.overObj ⟶ Y.E.overObj} {g : Y.E.overObj ⟶ Z.E.overObj}
    (hf : IsMorphismOver φ X Y f) (hg : IsMorphismOver ψ Y Z g) :
    IsMorphismOver (φ.comp ψ) X Z (f ≫ g) := by
  haveI := hf.isMonHom
  haveI := hg.isMonHom
  refine ⟨inferInstance, by rw [Category.assoc, hg.over_A, hf.over_A], ?_⟩
  rw [MessingVectorExtension.kerMap_comp (hf := hf.over_A) (hg := hg.over_A),
    Category.assoc, hg.ker_compat, ← Category.assoc, hf.ker_compat, Category.assoc,
    GroupSchemeHomOver.overHom_comp]

/-- A morphism over `φ` is a morphism over any linear map equal to `φ`. -/
theorem IsMorphismOver.congr_hom {φ ψ : VectorGroupHom n m S} (h : φ = ψ)
    {X : VectorExtensionBy A n} {Y : VectorExtensionBy A m} {f : X.E.overObj ⟶ Y.E.overObj}
    (hf : IsMorphismOver φ X Y f) : IsMorphismOver ψ X Y f := h ▸ hf

/-! ## 4. Isomorphism classes -/

/-- **Isomorphism of vector extensions with the same kernel identification.**

An isomorphism of extensions is a morphism over the *identity* of the kernel
vector group whose underlying morphism of total spaces is an isomorphism.  This
is the groupoid-level notion; the quotient below is taken only because the
classifying functor of Mazur–Messing I is a functor to *sets* of classes. -/
def IsoBy (X Y : VectorExtensionBy A n) : Prop :=
  ∃ f : X.E.overObj ⟶ Y.E.overObj,
    IsMorphismOver (GroupSchemeHomOver.id (vectorGroupOn n S)) X Y f ∧ IsIso f

theorem IsoBy.refl (X : VectorExtensionBy A n) : IsoBy X X :=
  ⟨𝟙 _, isMorphismOver_id X, inferInstance⟩

/-- **The inverse of an isomorphism of extensions is an isomorphism of
extensions** (proved): the inverse morphism is again a homomorphism over `A`
inducing the identity on the kernel vector group. -/
theorem IsMorphismOver.inv_of_isIso {X Y : VectorExtensionBy A n}
    {f : X.E.overObj ⟶ Y.E.overObj}
    (hf : IsMorphismOver (GroupSchemeHomOver.id (vectorGroupOn n S)) X Y f) [IsIso f] :
    IsMorphismOver (GroupSchemeHomOver.id (vectorGroupOn n S)) Y X (inv f) := by
  haveI := hf.isMonHom
  have hAinv : inv f ≫ X.proj = Y.proj := by
    rw [IsIso.inv_comp_eq, hf.over_A]
  refine ⟨?_, hAinv, ?_⟩
  · -- the inverse of an isomorphism of group objects is a homomorphism
    have : IsMonHom (asIso f).inv := inferInstance
    exact this
  · have hcomp : Y.toMessingVectorExtension.kerMap X.toMessingVectorExtension (inv f) hAinv ≫
        X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f hf.over_A = 𝟙 _ := by
      rw [← MessingVectorExtension.kerMap_comp (hf := hAinv) (hg := hf.over_A)]
      exact MessingVectorExtension.kerMap_eq _ _ (𝟙 _) (by simp)
    have hk := hf.ker_compat
    simp only [GroupSchemeHomOver.overHom_id, Category.comp_id] at hk ⊢
    rw [← hk, ← Category.assoc, hcomp, Category.id_comp]

theorem IsoBy.symm {X Y : VectorExtensionBy A n} (h : IsoBy X Y) : IsoBy Y X := by
  obtain ⟨f, hf, hiso⟩ := h
  haveI := hiso
  exact ⟨inv f, hf.inv_of_isIso, inferInstance⟩

theorem IsoBy.trans {X Y Z : VectorExtensionBy A n} (h : IsoBy X Y) (h' : IsoBy Y Z) :
    IsoBy X Z := by
  obtain ⟨f, hf, hfi⟩ := h
  obtain ⟨g, hg, hgi⟩ := h'
  haveI := hfi; haveI := hgi
  exact ⟨f ≫ g, (hf.comp hg).congr_hom (GroupSchemeHomOver.id_comp _), inferInstance⟩

/-- Isomorphism of extensions with fixed kernel is an equivalence relation. -/
def extensionSetoid (A : CommGroupSchemeOver S) (n : Type u) [Finite n] :
    Setoid (VectorExtensionBy A n) where
  r := IsoBy
  iseqv := ⟨IsoBy.refl, IsoBy.symm, IsoBy.trans⟩

/-- **The set of isomorphism classes of vector extensions of `A` by
`V(O_S^n)`**: `Ext(A, V(O_S^n))` of Mazur–Messing I, as an actual quotient of
the actual groupoid of extensions.  It is *not* supplied data. -/
def ExtVecClass (A : CommGroupSchemeOver S) (n : Type u) [Finite n] : Type (u + 1) :=
  Quotient (extensionSetoid A n)

/-- The class of an actual extension. -/
def extClass (X : VectorExtensionBy A n) : ExtVecClass A n := Quotient.mk _ X

theorem extClass_eq_iff {X Y : VectorExtensionBy A n} :
    extClass X = extClass Y ↔ IsoBy X Y := Quotient.eq

/-! ## 5. Pushout along a linear map of vector groups -/

/-- **The pushout of a vector extension along a linear map of vector groups**
(Mazur–Messing I: `f_*X`, the extension of `A` by `V(N)` obtained from an
extension `X` of `A` by `V(M)` and a linear map `f : V(M) → V(N)`), stated by
its universal property.

`u : X.E → Y.E` exhibits `Y` as the pushout of `X` along `φ` if `u` is a
morphism of extensions over `φ` and every morphism of extensions
`w : X → Z` over a composite `φ ≫ χ` factors *uniquely* through `u` by a
morphism of extensions over `χ`.

The quantification over an arbitrary further linear map `χ` (rather than only
over `χ = id`) is what makes the pushout compose; with `χ = id` it is the usual
statement that `Y` is initial among extensions by `V(O_S^m)` receiving `X` over
`φ`. -/
def IsExtensionPushout (φ : VectorGroupHom n m S) (X : VectorExtensionBy A n)
    (Y : VectorExtensionBy A m) (u : X.E.overObj ⟶ Y.E.overObj) : Prop :=
  IsMorphismOver φ X Y u ∧
    ∀ (l : Type u) [Finite l] (χ : VectorGroupHom m l S) (Z : VectorExtensionBy A l)
      (w : X.E.overObj ⟶ Z.E.overObj), IsMorphismOver (φ.comp χ) X Z w →
      ∃! v : Y.E.overObj ⟶ Z.E.overObj, IsMorphismOver χ Y Z v ∧ u ≫ v = w

/-- **An extension is its own pushout along the identity linear map** (proved).
-/
theorem isExtensionPushout_id (X : VectorExtensionBy A n) :
    IsExtensionPushout (GroupSchemeHomOver.id (vectorGroupOn n S)) X X (𝟙 _) := by
  refine ⟨isMorphismOver_id X, ?_⟩
  intro l _ χ Z w hw
  refine ⟨w, ⟨hw.congr_hom (GroupSchemeHomOver.id_comp χ), Category.id_comp _⟩, ?_⟩
  rintro v ⟨-, hv⟩
  rw [← hv, Category.id_comp]

/-- **Pushouts compose** (proved): pushing an extension out along `φ` and then
along `ψ` is a pushout along `φ ≫ ψ`.  This is the pasting law that makes the
classifying functor of §7 functorial. -/
theorem IsExtensionPushout.comp {φ : VectorGroupHom n m S} {ψ : VectorGroupHom m l S}
    {X : VectorExtensionBy A n} {Y : VectorExtensionBy A m} {Z : VectorExtensionBy A l}
    {u : X.E.overObj ⟶ Y.E.overObj} {v : Y.E.overObj ⟶ Z.E.overObj}
    (h : IsExtensionPushout φ X Y u) (h' : IsExtensionPushout ψ Y Z v) :
    IsExtensionPushout (φ.comp ψ) X Z (u ≫ v) := by
  refine ⟨h.1.comp h'.1, ?_⟩
  intro l' _ χ W w hw
  obtain ⟨v₁, ⟨hv₁, hv₁u⟩, hu₁⟩ :=
    h.2 l' (ψ.comp χ) W w (hw.congr_hom (GroupSchemeHomOver.comp_assoc φ ψ χ))
  obtain ⟨v₂, ⟨hv₂, hv₂v⟩, hu₂⟩ := h'.2 l' χ W v₁ hv₁
  refine ⟨v₂, ⟨hv₂, by rw [Category.assoc, hv₂v, hv₁u]⟩, ?_⟩
  rintro v₃ ⟨hv₃, hv₃u⟩
  refine hu₂ v₃ ⟨hv₃, ?_⟩
  exact hu₁ (v ≫ v₃) ⟨h'.1.comp hv₃, by rw [← Category.assoc, hv₃u]⟩

/-- **Uniqueness of the pushout** (proved): two pushouts of the same extension
along the same linear map are isomorphic as extensions with kernel
`V(O_S^m)`. -/
theorem IsExtensionPushout.unique {φ : VectorGroupHom n m S} {X : VectorExtensionBy A n}
    {Y Y' : VectorExtensionBy A m} {u : X.E.overObj ⟶ Y.E.overObj}
    {u' : X.E.overObj ⟶ Y'.E.overObj} (h : IsExtensionPushout φ X Y u)
    (h' : IsExtensionPushout φ X Y' u') : IsoBy Y Y' := by
  have hφ : φ.comp (GroupSchemeHomOver.id (vectorGroupOn m S)) = φ :=
    GroupSchemeHomOver.comp_id φ
  obtain ⟨v, ⟨hv, hvu⟩, -⟩ :=
    h.2 m (GroupSchemeHomOver.id _) Y' u' (h'.1.congr_hom hφ.symm)
  obtain ⟨v', ⟨hv', hv'u⟩, -⟩ :=
    h'.2 m (GroupSchemeHomOver.id _) Y u (h.1.congr_hom hφ.symm)
  obtain ⟨w₀, -, huniq⟩ := h.2 m (GroupSchemeHomOver.id _) Y u (h.1.congr_hom hφ.symm)
  obtain ⟨w₁, -, huniq'⟩ := h'.2 m (GroupSchemeHomOver.id _) Y' u' (h'.1.congr_hom hφ.symm)
  have h1 : v ≫ v' = 𝟙 _ := by
    rw [huniq (v ≫ v') ⟨(hv.comp hv').congr_hom (GroupSchemeHomOver.id_comp _), by
        rw [← Category.assoc, hvu, hv'u]⟩,
      huniq (𝟙 _) ⟨isMorphismOver_id Y, Category.comp_id _⟩]
  have h2 : v' ≫ v = 𝟙 _ := by
    rw [huniq' (v' ≫ v) ⟨(hv'.comp hv).congr_hom (GroupSchemeHomOver.id_comp _), by
        rw [← Category.assoc, hv'u, hvu]⟩,
      huniq' (𝟙 _) ⟨isMorphismOver_id Y', Category.comp_id _⟩]
  exact ⟨v, hv, ⟨v', h1, h2⟩⟩

/-- **Independence of the pushout of the chosen representative** (proved):
isomorphic extensions have isomorphic pushouts.  This is what makes the
pushout descend to isomorphism classes. -/
theorem IsExtensionPushout.congr_source {φ : VectorGroupHom n m S}
    {X X' : VectorExtensionBy A n} {Y Y' : VectorExtensionBy A m}
    {u : X.E.overObj ⟶ Y.E.overObj} {u' : X'.E.overObj ⟶ Y'.E.overObj}
    (e : IsoBy X X') (h : IsExtensionPushout φ X Y u)
    (h' : IsExtensionPushout φ X' Y' u') : IsoBy Y Y' := by
  obtain ⟨f, hf, hfi⟩ := e
  haveI := hfi
  have hg : IsMorphismOver (GroupSchemeHomOver.id (vectorGroupOn n S)) X' X (inv f) :=
    hf.inv_of_isIso
  have hφ : φ.comp (GroupSchemeHomOver.id (vectorGroupOn m S)) = φ :=
    GroupSchemeHomOver.comp_id φ
  have hid : (GroupSchemeHomOver.id (vectorGroupOn n S)).comp φ = φ :=
    GroupSchemeHomOver.id_comp φ
  obtain ⟨v, ⟨hv, hvu⟩, -⟩ :=
    h.2 m (GroupSchemeHomOver.id _) Y' (f ≫ u')
      (((hf.comp h'.1).congr_hom hid).congr_hom hφ.symm)
  obtain ⟨v', ⟨hv', hv'u⟩, -⟩ :=
    h'.2 m (GroupSchemeHomOver.id _) Y (inv f ≫ u)
      (((hg.comp h.1).congr_hom hid).congr_hom hφ.symm)
  obtain ⟨w₀, -, huniq⟩ := h.2 m (GroupSchemeHomOver.id _) Y u (h.1.congr_hom hφ.symm)
  obtain ⟨w₁, -, huniq'⟩ := h'.2 m (GroupSchemeHomOver.id _) Y' u' (h'.1.congr_hom hφ.symm)
  have hfg : f ≫ inv f = 𝟙 _ := by simp
  have hgf : inv f ≫ f = 𝟙 _ := by simp
  have h1 : v ≫ v' = 𝟙 _ := by
    rw [huniq (v ≫ v') ⟨(hv.comp hv').congr_hom (GroupSchemeHomOver.id_comp _), by
        rw [← Category.assoc, hvu, Category.assoc, hv'u, ← Category.assoc, hfg,
          Category.id_comp]⟩,
      huniq (𝟙 _) ⟨isMorphismOver_id Y, Category.comp_id _⟩]
  have h2 : v' ≫ v = 𝟙 _ := by
    rw [huniq' (v' ≫ v) ⟨(hv'.comp hv).congr_hom (GroupSchemeHomOver.id_comp _), by
        rw [← Category.assoc, hv'u, Category.assoc, hvu, ← Category.assoc, hgf,
          Category.id_comp]⟩,
      huniq' (𝟙 _) ⟨isMorphismOver_id Y', Category.comp_id _⟩]
  exact ⟨v, hv, ⟨v', h1, h2⟩⟩

/-- **Boundary (representability of the pushout of vector extensions).**

For every extension `X` of `A` by `V(O_S^n)` and every linear map
`φ : V(O_S^n) → V(O_S^m)` of vector groups, the pushout `φ_*X` exists as an
actual extension of `A` by `V(O_S^m)`.

Classically this is the quotient `(X.E ×_A V(O_S^m))/V(O_S^n)` of a scheme by a
free action of a vector group, i.e. one fpqc-descent/quotient construction; the
pinned Mathlib has no such quotient of schemes by a group scheme, and this
project builds none.  This is therefore isolated here as **one** exact
scheme-theoretic statement, and nothing assumes it: every result that needs
pushouts carries it as an explicit hypothesis. -/
def VectorExtensionPushoutRepresentability (A : CommGroupSchemeOver S) : Prop :=
  ∀ (n m : Type u) [Finite n] [Finite m] (φ : VectorGroupHom n m S)
    (X : VectorExtensionBy A n),
    ∃ (Y : VectorExtensionBy A m) (u : X.E.overObj ⟶ Y.E.overObj), IsExtensionPushout φ X Y u

namespace VectorExtensionPushoutRepresentability

variable (H : VectorExtensionPushoutRepresentability A)

/-- The pushout extension `φ_*X`, chosen by the pushout-representability
hypothesis. -/
def pushoutObj (φ : VectorGroupHom n m S) (X : VectorExtensionBy A n) :
    VectorExtensionBy A m :=
  (H n m φ X).choose

/-- The structural morphism `X → φ_*X` of the pushout. -/
def pushoutHom (φ : VectorGroupHom n m S) (X : VectorExtensionBy A n) :
    X.E.overObj ⟶ (H.pushoutObj φ X).E.overObj :=
  (H n m φ X).choose_spec.choose

/-- `φ_*X` really is a pushout of `X` along `φ`. -/
theorem isExtensionPushout_pushoutHom (φ : VectorGroupHom n m S) (X : VectorExtensionBy A n) :
    IsExtensionPushout φ X (H.pushoutObj φ X) (H.pushoutHom φ X) :=
  (H n m φ X).choose_spec.choose_spec

end VectorExtensionPushoutRepresentability

/-! ## 6. The Baer sum is not needed here

Mazur–Messing I introduces the abelian-group structure on `Ext(A, V)` (the Baer
sum) alongside the pushout.  The reduction formalised in this file — pushout,
the classifying functor, and the equivalence between representability and the
universal extension — uses **only** the pushout and the universal property, so
no Baer sum is constructed: adding it would be unused scaffolding.  (The group
structure is of course what makes `ExtVecClass A n` an `R`-module classically;
that statement is not needed for, and is not used by, §§7–9.)
-/

/-! ## 7. The classifying functor `ExtVec_A` -/

/-- **The classifying functor of Mazur–Messing I in the vector-module
variable**: `n ↦ ExtVecClass A n = Ext(A, V(O_S^n))`, with a linear map of
vector groups acting by **pushout**.

It is an actual function on actual isomorphism classes; the identity and
composition laws are proved below (`extVecMap_id`, `extVecMap_comp`). -/
def extVecMap (H : VectorExtensionPushoutRepresentability A) (φ : VectorGroupHom n m S) :
    ExtVecClass A n → ExtVecClass A m :=
  Quotient.map (H.pushoutObj φ) fun _ _ e =>
    IsExtensionPushout.congr_source e (H.isExtensionPushout_pushoutHom φ _)
      (H.isExtensionPushout_pushoutHom φ _)

@[simp] theorem extVecMap_extClass (H : VectorExtensionPushoutRepresentability A)
    (φ : VectorGroupHom n m S) (X : VectorExtensionBy A n) :
    extVecMap H φ (extClass X) = extClass (H.pushoutObj φ X) := rfl

/-- **Functoriality, identity law** (proved): the pushout along the identity
linear map is the identity on extension classes. -/
theorem extVecMap_id (H : VectorExtensionPushoutRepresentability A)
    (c : ExtVecClass A n) :
    extVecMap H (GroupSchemeHomOver.id (vectorGroupOn n S)) c = c := by
  refine Quotient.inductionOn c fun X => ?_
  exact extClass_eq_iff.2
    ((H.isExtensionPushout_pushoutHom _ X).unique (isExtensionPushout_id X))

/-- **Functoriality, composition law** (proved): pushing out along `φ` and then
along `ψ` is pushing out along `φ ≫ ψ`. -/
theorem extVecMap_comp (H : VectorExtensionPushoutRepresentability A)
    (φ : VectorGroupHom n m S) (ψ : VectorGroupHom m l S) (c : ExtVecClass A n) :
    extVecMap H ψ (extVecMap H φ c) = extVecMap H (φ.comp ψ) c := by
  refine Quotient.inductionOn c fun X => ?_
  exact extClass_eq_iff.2
    (((H.isExtensionPushout_pushoutHom φ X).comp
        (H.isExtensionPushout_pushoutHom ψ (H.pushoutObj φ X))).unique
      (H.isExtensionPushout_pushoutHom (φ.comp ψ) X))

/-! ### The kernel inclusion is a monomorphism, and induced kernel maps are
homomorphisms -/

/-- The kernel inclusion of a Messing vector extension is a monomorphism
(proved from the categorical kernel property). -/
theorem MessingVectorExtension.mono_incl (X : MessingVectorExtension A) : Mono X.incl := by
  constructor
  intro Z a b hab
  obtain ⟨c₀, -, hu⟩ := X.incl_isKernel (a ≫ X.incl) (by
    rw [Category.assoc, X.comp_trivial, MonObj.comp_one])
  rw [hu a rfl, hu b hab.symm]

/-- **A morphism into the kernel of a Messing extension is a homomorphism as
soon as its composite with the kernel inclusion is** (proved, by the
monomorphism property of the inclusion). -/
theorem isMonHom_of_comp_incl {W : CommGroupSchemeOver S} {X : MessingVectorExtension A}
    (g : W.overObj ⟶ X.ker.overObj) (h : IsMonHom (g ≫ X.incl)) : IsMonHom g := by
  haveI := X.mono_incl
  constructor
  · rw [← cancel_mono X.incl, Category.assoc, h.one_hom, IsMonHom.one_hom X.incl]
  · rw [← cancel_mono X.incl, Category.assoc, h.mul_hom, Category.assoc,
      IsMonHom.mul_hom X.incl, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

/-- **The map of kernels induced by a homomorphism of Messing extensions over
`A` is itself a homomorphism of group schemes** (proved). -/
instance MessingVectorExtension.isMonHom_kerMap (X Y : MessingVectorExtension A)
    (f : X.E.overObj ⟶ Y.E.overObj) [IsMonHom f] (hf : f ≫ Y.proj = X.proj) :
    IsMonHom (X.kerMap Y f hf) :=
  isMonHom_of_comp_incl _ (by rw [X.kerMap_comp_incl Y f hf]; infer_instance)

@[simp] lemma _root_.VasiuICM.GroupSchemeHomOver.overHom_ofOverHom
    {G H : CommGroupSchemeOver S} (f : G.overObj ⟶ H.overObj) [IsMonHom f] :
    (GroupSchemeHomOver.ofOverHom f).overHom = f := by
  apply Over.OverMorphism.ext; rfl

/-- **The linear map of vector groups induced on the kernels** by a
homomorphism of extensions over `A`: this is the map `φ` for which the
homomorphism is a morphism of extensions in the sense of §3. -/
def kerVectorGroupHom {k m : Type u} [Finite k] [Finite m] {U : VectorExtensionBy A k}
    {Z : VectorExtensionBy A m} (f : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f]
    (hf : f ≫ Z.proj = U.proj) : VectorGroupHom k m S :=
  (U.kerIso.symm.toGroupSchemeHomOver).comp
    ((GroupSchemeHomOver.ofOverHom
        (U.toMessingVectorExtension.kerMap Z.toMessingVectorExtension f hf)).comp
      Z.kerIso.toGroupSchemeHomOver)

/-- A homomorphism of extensions over `A` is a morphism of extensions over the
linear map it induces on the kernels (proved). -/
theorem isMorphismOver_kerVectorGroupHom {k m : Type u} [Finite k] [Finite m]
    {U : VectorExtensionBy A k} {Z : VectorExtensionBy A m}
    (f : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f] (hf : f ≫ Z.proj = U.proj) :
    IsMorphismOver (kerVectorGroupHom f hf) U Z f := by
  refine ⟨inferInstance, hf, ?_⟩
  rw [kerVectorGroupHom, GroupSchemeHomOver.overHom_comp, GroupSchemeHomOver.overHom_comp,
    GroupSchemeHomOver.overHom_ofOverHom, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [U.kerIso.overHom_comp_symm, Category.id_comp]

/-! ## 8. Representability and the universal vector extension -/

/-- **Boundary (short five lemma for vector extensions).**

A morphism of extensions of `A` by the *same* vector group `V(O_S^m)` which is
the identity on the kernel and on `A` is an isomorphism.  For fppf sheaves of
abelian groups this is the short five lemma; in the pinned Mathlib there is no
fppf-sheaf-theoretic five lemma for group schemes, so it is isolated here as a
single statement.  Nothing assumes it. -/
def ExtensionShortFiveLemma (A : CommGroupSchemeOver S) : Prop :=
  ∀ (m : Type u) [Finite m] (Y Z : VectorExtensionBy A m) (v : Y.E.overObj ⟶ Z.E.overObj),
    IsMorphismOver (GroupSchemeHomOver.id (vectorGroupOn m S)) Y Z v → IsIso v

/-- **Representability of the classifying functor by the extension `U`**
(Mazur–Messing I): for every finite free vector group `V(O_S^m)`, pushing `U`
forward is a **bijection**

```text
Hom(V(O_S^k), V(O_S^m))  ≃  ExtVecClass A m = Ext(A, V(O_S^m)).
```

Naturality in `m` is automatic here, because the map is `φ ↦ φ_*U` and the
functor's action is the pushout (`extVecMap_comp`). -/
def ExtVecRepresentation (H : VectorExtensionPushoutRepresentability A)
    {k : Type u} [Finite k] (U : VectorExtensionBy A k) : Prop :=
  ∀ (m : Type u) [Finite m],
    Function.Bijective fun φ : VectorGroupHom k m S => extVecMap H φ (extClass U)

/-- **The functor `ExtVec_A` is represented by the vector group `V(O_S^k)`**:
there is an extension `U` of `A` by `V(O_S^k)` whose pushouts exhaust, without
repetition, all isomorphism classes of vector extensions of `A`. -/
def VectorExtensionFunctorRepresentedBy (H : VectorExtensionPushoutRepresentability A)
    (k : Type u) [Finite k] : Prop :=
  ∃ U : VectorExtensionBy A k, ExtVecRepresentation H U

/-- **(A) A universal Messing vector extension represents the classifying
functor** (proved).

If `U` is an extension of `A` by `V(O_S^k)` whose underlying Messing extension
is universal, then `φ ↦ φ_*U` is a bijection from linear maps
`V(O_S^k) → V(O_S^m)` onto isomorphism classes of extensions of `A` by
`V(O_S^m)`.  Injectivity uses only the uniqueness half of the universal
property; surjectivity uses the existence half together with the pushout and
the short five lemma. -/
theorem extVecRepresentation_of_isUniversal (H : VectorExtensionPushoutRepresentability A)
    (hfive : ExtensionShortFiveLemma A) {k : Type u} [Finite k] (U : VectorExtensionBy A k)
    (hU : IsUniversalMessingVectorExtension U.toMessingVectorExtension) :
    ExtVecRepresentation H U := by
  intro m _
  constructor
  · intro φ ψ hpq
    obtain ⟨e, he, hei⟩ := extClass_eq_iff.1 hpq
    have hφ := H.isExtensionPushout_pushoutHom φ U
    have hψ := H.isExtensionPushout_pushoutHom ψ U
    have h1 : IsMorphismOver φ U (H.pushoutObj ψ U) (H.pushoutHom φ U ≫ e) :=
      (hφ.1.comp he).congr_hom (GroupSchemeHomOver.comp_id φ)
    obtain ⟨f₀, -, huniq⟩ := hU (H.pushoutObj ψ U).toMessingVectorExtension
    have heq : H.pushoutHom φ U ≫ e = H.pushoutHom ψ U := by
      rw [huniq _ ⟨h1.isMonHom, h1.over_A⟩, huniq _ ⟨hψ.1.isMonHom, hψ.1.over_A⟩]
    have hkm : U.toMessingVectorExtension.kerMap (H.pushoutObj ψ U).toMessingVectorExtension
          (H.pushoutHom ψ U) hψ.1.over_A
        = U.toMessingVectorExtension.kerMap (H.pushoutObj ψ U).toMessingVectorExtension
          (H.pushoutHom φ U ≫ e) h1.over_A :=
      MessingVectorExtension.kerMap_eq _ _ _ (by
        rw [MessingVectorExtension.kerMap_comp_incl, heq])
    have hcompat : U.kerIso.overHom ≫ φ.overHom = U.kerIso.overHom ≫ ψ.overHom := by
      rw [← h1.ker_compat, ← hψ.1.ker_compat, hkm]
    have : φ.overHom = ψ.overHom := (cancel_epi U.kerIso.overHom).1 hcompat
    exact GroupSchemeHomOver.ext_toHom (congrArg CommaMorphism.left this)
  · refine fun c => Quotient.inductionOn c fun Z => ?_
    obtain ⟨f, ⟨hfmon, hfA⟩, -⟩ := hU Z.toMessingVectorExtension
    haveI := hfmon
    refine ⟨kerVectorGroupHom f hfA, ?_⟩
    obtain ⟨v, ⟨hv, -⟩, -⟩ :=
      (H.isExtensionPushout_pushoutHom (kerVectorGroupHom f hfA) U).2 m
        (GroupSchemeHomOver.id _) Z f
        ((isMorphismOver_kerVectorGroupHom f hfA).congr_hom
          (GroupSchemeHomOver.comp_id _).symm)
    haveI := hfive m (H.pushoutObj (kerVectorGroupHom f hfA) U) Z v hv
    exact extClass_eq_iff.2 ⟨v, hv, inferInstance⟩

/-- **Rigidity of an extension** (Mazur–Messing I: `Hom(E, V) = 0` for the
universal extension `E` and any vector group `V`): every homomorphism of group
schemes from the total space of `X` to a vector group is trivial. -/
def VectorExtensionHomRigidity (X : MessingVectorExtension A) : Prop :=
  ∀ (m : Type u) [Finite m] (h : X.E.overObj ⟶ (vectorGroupOn m S).overObj),
    IsMonHom h → h = 1

/-- **Rigidity implies uniqueness of morphisms of extensions** (proved).

Two homomorphisms `U.E → Z.E` over `A` differ by a homomorphism `U.E → Z.ker`,
i.e. by a homomorphism into a vector group; if `U` is rigid, that difference is
trivial and the two morphisms agree.  This is the step that upgrades the
existence half of the universal property to the `∃!` form. -/
theorem hom_unique_of_rigidity {k : Type u} [Finite k] {U : VectorExtensionBy A k}
    (hR : VectorExtensionHomRigidity U.toMessingVectorExtension) {m : Type u} [Finite m]
    (Z : VectorExtensionBy A m) {f g : U.E.overObj ⟶ Z.E.overObj}
    (hf : IsMonHom f) (hg : IsMonHom g) (hfA : f ≫ Z.proj = U.proj)
    (hgA : g ≫ Z.proj = U.proj) : f = g := by
  haveI := hf; haveI := hg
  have hdmon : IsMonHom (f * g⁻¹) := by
    rw [Hom.mul_def, Hom.inv_def]
    infer_instance
  have hdproj : (f * g⁻¹) ≫ Z.proj = 1 := by
    rw [MonObj.mul_comp, Hom.inv_def, Category.assoc, GrpObj.inv_hom,
      ← Category.assoc, hfA, hgA, ← Hom.inv_def, mul_inv_cancel]
  obtain ⟨e, he, -⟩ := Z.toMessingVectorExtension.incl_isKernel (f * g⁻¹) hdproj
  haveI : IsMonHom e := isMonHom_of_comp_incl e (by rw [he]; exact hdmon)
  have h0 : e ≫ Z.kerIso.overHom = 1 := hR m _ inferInstance
  have he0 : e = 1 := by
    have h1 := congrArg (fun t => t ≫ Z.kerIso.symm.overHom) h0
    simp only [Category.assoc, GroupSchemeIsoOver.overHom_comp_symm, Category.comp_id,
      MonObj.one_comp] at h1
    exact h1
  have : f * g⁻¹ = 1 := by rw [← he, he0, MonObj.one_comp]
  exact mul_inv_eq_one.1 this

/-- **(B) A representing extension is a universal Messing vector extension**
(proved, from three explicit inputs).

If `U` represents the classifying functor, if `U` is rigid, and if every finite
locally free vector group over `S` is globally free (so that every Messing
extension of `A` has a kernel identification and hence defines a class), then
the underlying Messing extension of `U` satisfies Messing's universal property.

The freeness hypothesis is exactly the gap between the source-facing kernel
class `IsVectorGroupLocally` and the finite free vector groups used to index
the classifying functor; it is not silently assumed anywhere. -/
theorem isUniversal_of_extVecRepresentation (H : VectorExtensionPushoutRepresentability A)
    (hfree : LocallyFreeVectorGroupsAreFree S) {k : Type u} [Finite k]
    {U : VectorExtensionBy A k} (hrep : ExtVecRepresentation H U)
    (hR : VectorExtensionHomRigidity U.toMessingVectorExtension) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension := by
  intro Y
  obtain ⟨m, hm, ⟨eker⟩⟩ := hfree Y.ker Y.ker_vec
  haveI := hm
  let Z : VectorExtensionBy A m := ⟨Y, eker⟩
  obtain ⟨φ, hφ⟩ := (hrep m).2 (extClass Z)
  obtain ⟨w, hw, hwi⟩ := extClass_eq_iff.1 hφ
  have hu := H.isExtensionPushout_pushoutHom φ U
  have hmor : IsMorphismOver φ U Z (H.pushoutHom φ U ≫ w) :=
    (hu.1.comp hw).congr_hom (GroupSchemeHomOver.comp_id φ)
  refine ⟨H.pushoutHom φ U ≫ w, ⟨hmor.isMonHom, hmor.over_A⟩, ?_⟩
  rintro f ⟨hfmon, hfA⟩
  exact hom_unique_of_rigidity hR Z hfmon hmor.isMonHom hfA hmor.over_A

/-! ## 9. The remaining classical theorem, isolated -/

/-- **The exact classical theorem of Mazur–Messing that remains to be proved.**

Rather than "there exists some universal extension", the remaining content is:
there is a finite free vector group `V(O_S^k)` and an extension `U` of `A` by
it which (i) represents the classifying functor `ExtVec_A` and (ii) is rigid —
given that pushouts of vector extensions exist.

Everything else on the route to the universal Messing vector extension has been
proved in this file. -/
def MazurMessingRepresentabilityTheorem (A : CommGroupSchemeOver S) : Prop :=
  ∃ (H : VectorExtensionPushoutRepresentability A) (k : Type u) (_ : Finite k)
    (U : VectorExtensionBy A k),
    ExtVecRepresentation H U ∧ VectorExtensionHomRigidity U.toMessingVectorExtension

/-- **The payoff** (proved): the classical Mazur–Messing representability
theorem, together with the (unproved, explicitly carried) statement that finite
locally free vector groups over `S` are free, gives the existence of a universal
Messing vector extension of `A` — the single source-facing boundary left by
round M-CRYS 6B. -/
theorem messingUniversalVectorExtensionExists_of_representability
    (hfree : LocallyFreeVectorGroupsAreFree S) (h : MazurMessingRepresentabilityTheorem A) :
    MessingUniversalVectorExtensionExistsStatement A := by
  obtain ⟨H, k, hk, U, hrep, hR⟩ := h
  haveI := hk
  exact ⟨U.toMessingVectorExtension,
    isUniversal_of_extVecRepresentation H hfree hrep hR⟩

/-- **Conversely** (proved): a universal Messing vector extension whose kernel
is globally free, together with pushouts and the short five lemma, yields the
representability half of the classical theorem. -/
theorem extVecRepresentation_of_universal_extension
    (H : VectorExtensionPushoutRepresentability A) (hfive : ExtensionShortFiveLemma A)
    {k : Type u} [Finite k] (U : VectorExtensionBy A k)
    (hU : IsUniversalMessingVectorExtension U.toMessingVectorExtension) :
    VectorExtensionFunctorRepresentedBy H k :=
  ⟨U, extVecRepresentation_of_isUniversal H hfive U hU⟩

/-! ## 10. Optional identification of the representing vector group (not used)

Classically the representing vector group is `V(K)` with `K = ω_{A^∨} ≅
(R¹f_*O_A)^∨`.  That identification requires a genuine dual abelian scheme (the
representability of `Pic⁰` with its Poincaré biextension) and coherent
cohomology, neither of which exists in this project.  It is therefore recorded
below as a **separate, future comparison statement**, parametrised by whatever
vector group a later round produces as `V(ω_{A^∨})`; it is never used in the
construction of the classifying functor, in the representability statement, or
in the equivalence with the universal extension. -/

/-- **Future comparison (not used anywhere).**  The representing vector group
`V(O_S^k)` of §8 is isomorphic, as a group scheme over `S`, to the vector group
`Dual` supplied by a later duality theory (intended: `V(ω_{A^∨})`).

This is a comparison statement only.  Nothing in §§1–9 mentions it, and it does
not enter the definition of `ExtVecRepresentation` or of
`MazurMessingRepresentabilityTheorem`. -/
def RepresentingVectorGroupComparison (k : Type u) [Finite k] (Dual : CommGroupSchemeOver S) :
    Prop :=
  Nonempty (GroupSchemeIsoOver (vectorGroupOn k S) Dual)

/-! ## 12. Hostile tests -/

/-- **Hostile test (representing object is unique).**  If two extensions `U`
(with kernel `V(O_S^k)`) and `U'` (with kernel `V(O_S^{k'})`) both represent the
classifying functor, then the two kernel vector groups are isomorphic: there are
mutually inverse linear maps between them.

Hence a "wrong" kernel `k'` — one whose vector group is not isomorphic to the
right one — cannot satisfy representability. -/
theorem representing_kernels_iso (H : VectorExtensionPushoutRepresentability A)
    {k k' : Type u} [Finite k] [Finite k'] {U : VectorExtensionBy A k}
    {U' : VectorExtensionBy A k'} (hrep : ExtVecRepresentation H U)
    (hrep' : ExtVecRepresentation H U') :
    ∃ (φ : VectorGroupHom k k' S) (χ : VectorGroupHom k' k S),
      φ.comp χ = GroupSchemeHomOver.id _ ∧ χ.comp φ = GroupSchemeHomOver.id _ := by
  obtain ⟨φ, hφ⟩ := (hrep k').2 (extClass U')
  obtain ⟨χ, hχ⟩ := (hrep' k).2 (extClass U)
  dsimp only at hφ hχ
  refine ⟨φ, χ, ?_, ?_⟩
  · refine (hrep k).1 ?_
    dsimp only
    rw [← extVecMap_comp, hφ, hχ, extVecMap_id]
  · refine (hrep' k').1 ?_
    dsimp only
    rw [← extVecMap_comp, hχ, hφ, extVecMap_id]

/-- **Hostile test (an arbitrary extension with the right kernel does not
represent).**  If `U` represents the classifying functor and the pushout of `U`
along a linear map `ψ` *also* represents it, then `ψ` is an isomorphism of
vector groups.

In particular: pushing the universal extension forward along a non-invertible
endomorphism of its kernel (e.g. multiplication by a non-unit, or the zero map)
produces an extension with the *same* kernel — hence of the same rank — which
does **not** represent `ExtVec_A`.  Rank of the kernel is not sufficient. -/
theorem isIso_of_pushout_represents (H : VectorExtensionPushoutRepresentability A)
    {k k' : Type u} [Finite k] [Finite k'] {U : VectorExtensionBy A k}
    (hrep : ExtVecRepresentation H U) (ψ : VectorGroupHom k k' S)
    (hrep' : ExtVecRepresentation H (H.pushoutObj ψ U)) :
    ∃ χ : VectorGroupHom k' k S,
      ψ.comp χ = GroupSchemeHomOver.id _ ∧ χ.comp ψ = GroupSchemeHomOver.id _ := by
  have key : ∀ (m : Type u) [Finite m] (φ : VectorGroupHom k' m S),
      extVecMap H φ (extClass (H.pushoutObj ψ U)) = extVecMap H (ψ.comp φ) (extClass U) := by
    intro m _ φ
    rw [← extVecMap_comp]
    rfl
  -- surjectivity at `m = k` produces a right inverse
  obtain ⟨χ, hχ⟩ := (hrep' k).2 (extVecMap H (GroupSchemeHomOver.id _) (extClass U))
  dsimp only at hχ
  rw [key k χ] at hχ
  have hright : ψ.comp χ = GroupSchemeHomOver.id _ := (hrep k).1 hχ
  refine ⟨χ, hright, ?_⟩
  -- injectivity at `m = k'` upgrades it to a two-sided inverse
  refine (hrep' k').1 ?_
  dsimp only
  rw [key k' (χ.comp ψ), key k' (GroupSchemeHomOver.id _),
    ← GroupSchemeHomOver.comp_assoc, hright, GroupSchemeHomOver.id_comp,
    GroupSchemeHomOver.comp_id]

/-- A homomorphism out of the trivial vector group `V(O_S^∅)` is unique
(proved): the zero section of `𝔸(∅; S)` is inverse to its structure
morphism. -/
theorem subsingleton_vectorGroupHom_of_isEmpty {k m : Type u} [IsEmpty k] :
    Subsingleton (VectorGroupHom k m S) := by
  have hz : VectorGroup.proj k S ≫ VectorGroup.zero k S = 𝟙 _ := by
    refine AffineSpace.hom_ext ?_ (fun i => isEmptyElim i)
    simp
  refine ⟨fun f g => GroupSchemeHomOver.ext_toHom ?_⟩
  have hf : VectorGroup.zero k S ≫ f.toHom = (vectorGroupOn m S).one := f.map_one
  have hg : VectorGroup.zero k S ≫ g.toHom = (vectorGroupOn m S).one := g.map_one
  calc f.toHom = (VectorGroup.proj k S ≫ VectorGroup.zero k S) ≫ f.toHom := by
        rw [hz, Category.id_comp]
    _ = VectorGroup.proj k S ≫ (vectorGroupOn m S).one := by rw [Category.assoc, hf]
    _ = (VectorGroup.proj k S ≫ VectorGroup.zero k S) ≫ g.toHom := by
        rw [Category.assoc, hg]
    _ = g.toHom := by rw [hz, Category.id_comp]

/-- **Hostile test (representability is not vacuous).**  If the representing
vector group were the *trivial* one `V(O_S^∅)`, then every vector extension of
`A` by every finite free vector group would be isomorphic to every other, i.e.
`ExtVec_A` would be constant with a single class.

So representability by a trivial (or too small) kernel is a strong, generally
false statement: the definition of §8 has real content. -/
theorem extVecClass_subsingleton_of_empty_representing_kernel
    (H : VectorExtensionPushoutRepresentability A) {k : Type u} [Finite k] [IsEmpty k]
    {U : VectorExtensionBy A k} (hrep : ExtVecRepresentation H U) (m : Type u) [Finite m] :
    Subsingleton (ExtVecClass A m) := by
  haveI : Subsingleton (VectorGroupHom k m S) := subsingleton_vectorGroupHom_of_isEmpty
  refine ⟨fun c c' => ?_⟩
  obtain ⟨φ, hφ⟩ := (hrep m).2 c
  obtain ⟨ψ, hψ⟩ := (hrep m).2 c'
  dsimp only at hφ hψ
  rw [← hφ, ← hψ, Subsingleton.elim φ ψ]

end Messing
end Dieudonne
end Va3
