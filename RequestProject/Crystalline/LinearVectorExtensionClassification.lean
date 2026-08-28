import RequestProject.Crystalline.VectorExtensionClassification
import RequestProject.Crystalline.LinearMessingVectorExtension

/-!
# Classification of vector extensions in the source-correct linear category (§11)

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §1: the category of extensions of a
  commutative group scheme `A` by a **vector group**; a morphism of extensions
  induces an **`O_S`-linear** map of the kernels, the classifying functor
  `W ↦ Ext(A, W)` is a functor on the category of vector groups and *linear*
  maps, and the universal extension is the object representing it.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I and IV.

## What this file repairs (round M-CRYS 6D, §11)

`RequestProject/Crystalline/VectorExtensionClassification.lean` carries out the
Mazur–Messing categorical reduction with the load-bearing variable

```text
VectorGroupHom n m S = GroupSchemeHomOver (V(O_S^n)) (V(O_S^m)),
```

i.e. with *all* homomorphisms of the underlying additive group schemes.  By
`RequestProject/Crystalline/VectorGroupFrobeniusTest.lean` that category is
strictly larger than the Mazur–Messing category of vector groups (Frobenius).

This file redoes the whole reduction with

```text
LinearVectorGroupHom n m S =
  VasiuICM.LinearVectorGroupHomOver (V(O_S^n)) (V(O_S^m)),
```

and with kernel identifications which are **linear** isomorphisms of vector
groups (`VasiuICM.LinearVectorGroupIsoOver`), on objects which are
`Va3.Dieudonne.Messing.LinearMessingVectorExtension`s (actual `O_S`-module
kernel).  Nothing is duplicated needlessly: the group-level content is reused
through the forgetful maps `toVectorExtensionBy` and
`LinearVectorGroupHomOver.toGroupSchemeHom`, and only the *quantifiers* — which
range over the smaller, source-correct category — are restated.

Contents:

1. `LinearVectorExtensionBy A n` and its forgetful map to `VectorExtensionBy`;
2. `IsLinearMorphismOver`, with identity, composition, and inverses;
3. `LinearIsoBy`, the setoid, and `LinearExtVecClass A n`;
4. `IsLinearExtensionPushout`, with the pasting law and uniqueness;
5. `linExtVecMap`, with `linExtVecMap_id` and `linExtVecMap_comp`;
6. `LinearExtVecRepresentation`, and the two implications relating it to
   `IsUniversalLinearMessingVectorExtension`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace VasiuICM

variable {S : Scheme.{u}} {V W U : VectorGroupSchemeOver S}

/-- The underlying homomorphism of group schemes of the identity linear
morphism is the identity homomorphism. -/
@[simp] theorem LinearVectorGroupHomOver.toGroupSchemeHom_id (V : VectorGroupSchemeOver S) :
    (LinearVectorGroupHomOver.id V).toGroupSchemeHom
      = GroupSchemeHomOver.id V.toCommGroupSchemeOver :=
  GroupSchemeHomOver.ext_toHom rfl

/-- The underlying homomorphism of group schemes of a composite of linear
morphisms is the composite of the underlying homomorphisms. -/
@[simp] theorem LinearVectorGroupHomOver.toGroupSchemeHom_comp
    (f : LinearVectorGroupHomOver V W) (g : LinearVectorGroupHomOver W U) :
    (f.comp g).toGroupSchemeHom = f.toGroupSchemeHom.comp g.toGroupSchemeHom :=
  GroupSchemeHomOver.ext_toHom rfl

/-- The underlying morphism of `Over S` of a linear morphism of vector
groups. -/
abbrev LinearVectorGroupHomOver.overHom (f : LinearVectorGroupHomOver V W) :
    V.toCommGroupSchemeOver.overObj ⟶ W.toCommGroupSchemeOver.overObj :=
  f.toGroupSchemeHom.overHom

/-- The homomorphism of group schemes underlying a linear isomorphism, as the
homomorphism underlying the linear morphism. -/
@[simp] theorem LinearVectorGroupIsoOver.toGroupSchemeIsoOver_toGroupSchemeHomOver
    (e : LinearVectorGroupIsoOver V W) :
    e.toGroupSchemeIsoOver.toGroupSchemeHomOver
      = e.toLinearVectorGroupHomOver.toGroupSchemeHom := rfl

/-- Two isomorphisms of group schemes with the same underlying morphism of
carriers are equal. -/
theorem GroupSchemeIsoOver.ext_toHom {G H : CommGroupSchemeOver S}
    {e e' : GroupSchemeIsoOver G H} (h : e.toHom = e'.toHom) : e = e' := by
  cases e with | mk f hf => cases e' with | mk g hg =>
    cases f; cases g; simp_all

/-- The forgetful map to isomorphisms of group schemes commutes with taking
inverses. -/
@[simp] theorem LinearVectorGroupIsoOver.toGroupSchemeIsoOver_symm
    (e : LinearVectorGroupIsoOver V W) :
    e.symm.toGroupSchemeIsoOver = e.toGroupSchemeIsoOver.symm :=
  GroupSchemeIsoOver.ext_toHom rfl

/-- The homomorphism of group schemes underlying the inverse of a linear
isomorphism is the inverse of the underlying isomorphism of group schemes. -/
theorem LinearVectorGroupIsoOver.symm_toGroupSchemeHom
    (e : LinearVectorGroupIsoOver V W) :
    e.symm.toLinearVectorGroupHomOver.toGroupSchemeHom
      = e.toGroupSchemeIsoOver.symm.toGroupSchemeHomOver :=
  GroupSchemeHomOver.ext_toHom rfl

/-- The morphism of `Over S` underlying the inverse of a linear isomorphism. -/
theorem LinearVectorGroupIsoOver.symm_overHom (e : LinearVectorGroupIsoOver V W) :
    e.symm.toLinearVectorGroupHomOver.overHom = e.toGroupSchemeIsoOver.symm.overHom :=
  congrArg GroupSchemeHomOver.overHom e.symm_toGroupSchemeHom

/-- The morphism of `Over S` underlying a composite of linear morphisms. -/
@[simp] theorem LinearVectorGroupHomOver.overHom_comp (f : LinearVectorGroupHomOver V W)
    (g : LinearVectorGroupHomOver W U) :
    (f.comp g).overHom = f.overHom ≫ g.overHom := by
  show (f.comp g).toGroupSchemeHom.overHom
      = f.toGroupSchemeHom.overHom ≫ g.toGroupSchemeHom.overHom
  rw [LinearVectorGroupHomOver.toGroupSchemeHom_comp, GroupSchemeHomOver.overHom_comp]

/-- The morphism of `Over S` underlying the identity linear morphism. -/
@[simp] theorem LinearVectorGroupHomOver.overHom_id (V : VectorGroupSchemeOver S) :
    (LinearVectorGroupHomOver.id V).overHom = 𝟙 _ := by
  show (LinearVectorGroupHomOver.id V).toGroupSchemeHom.overHom = 𝟙 _
  rw [LinearVectorGroupHomOver.toGroupSchemeHom_id, GroupSchemeHomOver.overHom_id]

end VasiuICM

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}}

/-! ## 1. The source-correct vector-group category -/

/-- **The vector group `V(O_S^n)` of a finite free module, as an actual
`O_S`-module object** (Mazur–Messing I §1).  Unlike
`Va3.Dieudonne.Messing.vectorGroupOn`, this remembers the scalar action. -/
abbrev linVectorGroupOn (n : Type u) (S : Scheme.{u}) : VectorGroupSchemeOver S :=
  VectorGroup.stdVectorGroup n S

/-- **A linear map of vector groups** `V(O_S^n) → V(O_S^m)`: an actual
homomorphism of group schemes over `S` which commutes with the scalar actions.
This — and *not* `Va3.Dieudonne.Messing.VectorGroupHom` — is the morphism
notion of Mazur–Messing I §1. -/
abbrev LinearVectorGroupHom (n m : Type u) (S : Scheme.{u}) : Type u :=
  LinearVectorGroupHomOver (linVectorGroupOn n S) (linVectorGroupOn m S)

/-- The homomorphism of group schemes underlying the identity linear
endomorphism of `V(O_S^n)`, in the form used by the group-level classification
file. -/
theorem toGroupSchemeHom_id_std (n : Type u) (S : Scheme.{u}) :
    (LinearVectorGroupHomOver.id (linVectorGroupOn n S)).toGroupSchemeHom
      = GroupSchemeHomOver.id (vectorGroupOn n S) :=
  GroupSchemeHomOver.ext_toHom rfl

/-- The homomorphism of group schemes underlying a composite of linear maps of
standard vector groups. -/
theorem toGroupSchemeHom_comp_std {n m l : Type u} (φ : LinearVectorGroupHom n m S)
    (ψ : LinearVectorGroupHom m l S) :
    (φ.comp ψ).toGroupSchemeHom
      = (φ.toGroupSchemeHom : VectorGroupHom n m S).comp
          (ψ.toGroupSchemeHom : VectorGroupHom m l S) :=
  GroupSchemeHomOver.ext_toHom rfl

/-! ## 2. Extensions with a fixed kernel vector group, linearly identified -/

/-- **A vector extension of `A` with kernel linearly identified with
`V(O_S^n)`** (Mazur–Messing I §1).

The datum is a `Va3.Dieudonne.Messing.LinearMessingVectorExtension` — whose
kernel is an actual `O_S`-module object — together with an actual **linear**
isomorphism of vector groups between that kernel and `V(O_S^n)`.  In
`Va3.Dieudonne.Messing.VectorExtensionBy` the identification was only an
isomorphism of group schemes. -/
structure LinearVectorExtensionBy (A : CommGroupSchemeOver S) (n : Type u) [Finite n] where
  /-- The underlying extension with an `O_S`-module kernel. -/
  toLinearMessingVectorExtension : LinearMessingVectorExtension A
  /-- The identification of the kernel with `V(O_S^n)`, as an actual linear
  isomorphism of vector groups. -/
  kerIso : LinearVectorGroupIsoOver toLinearMessingVectorExtension.ker (linVectorGroupOn n S)

namespace LinearVectorExtensionBy

variable {A : CommGroupSchemeOver S} {n m l : Type u} [Finite n] [Finite m] [Finite l]

/-- The total space of the extension. -/
abbrev E (X : LinearVectorExtensionBy A n) : CommGroupSchemeOver S :=
  X.toLinearMessingVectorExtension.E

/-- The kernel of the extension, with its `O_S`-module structure. -/
abbrev ker (X : LinearVectorExtensionBy A n) : VectorGroupSchemeOver S :=
  X.toLinearMessingVectorExtension.ker

/-- The projection `E → A`. -/
abbrev proj (X : LinearVectorExtensionBy A n) : X.E.overObj ⟶ A.overObj :=
  X.toLinearMessingVectorExtension.proj

/-- The kernel inclusion. -/
abbrev incl (X : LinearVectorExtensionBy A n) :
    X.ker.toCommGroupSchemeOver.overObj ⟶ X.E.overObj :=
  X.toLinearMessingVectorExtension.incl

/-- **Forgetting the linear structure**: the underlying extension with a
group-scheme-only kernel identification.  There is no map back. -/
def toVectorExtensionBy (X : LinearVectorExtensionBy A n) : VectorExtensionBy A n where
  toMessingVectorExtension := X.toLinearMessingVectorExtension.toMessingVectorExtension
  kerIso := X.kerIso.toGroupSchemeIsoOver

@[simp] lemma toVectorExtensionBy_kerIso (X : LinearVectorExtensionBy A n) :
    X.toVectorExtensionBy.kerIso = X.kerIso.toGroupSchemeIsoOver := rfl

@[simp] lemma toVectorExtensionBy_toMessingVectorExtension
    (X : LinearVectorExtensionBy A n) :
    X.toVectorExtensionBy.toMessingVectorExtension
      = X.toLinearMessingVectorExtension.toMessingVectorExtension := rfl

end LinearVectorExtensionBy

/-! ## 3. Morphisms of extensions over a linear map of vector groups -/

variable {A : CommGroupSchemeOver S} {n m l : Type u} [Finite n] [Finite m] [Finite l]

/-- **A morphism of vector extensions lying over the linear map `φ` of vector
groups** (Mazur–Messing I §1).

A homomorphism `f` of the total spaces over `A` whose induced map of kernels is
`φ` under the two **linear** kernel identifications.  The difference with
`Va3.Dieudonne.Messing.IsMorphismOver` is that `φ` is required to be a linear
map of vector groups, not merely a homomorphism of the underlying additive
group schemes. -/
def IsLinearMorphismOver (φ : LinearVectorGroupHom n m S)
    (X : LinearVectorExtensionBy A n) (Y : LinearVectorExtensionBy A m)
    (f : X.E.overObj ⟶ Y.E.overObj) : Prop :=
  IsMorphismOver φ.toGroupSchemeHom X.toVectorExtensionBy Y.toVectorExtensionBy f

theorem isLinearMorphismOver_iff {φ : LinearVectorGroupHom n m S}
    {X : LinearVectorExtensionBy A n} {Y : LinearVectorExtensionBy A m}
    {f : X.E.overObj ⟶ Y.E.overObj} :
    IsLinearMorphismOver φ X Y f ↔
      IsMorphismOver φ.toGroupSchemeHom X.toVectorExtensionBy Y.toVectorExtensionBy f :=
  Iff.rfl

theorem IsLinearMorphismOver.isMonHom {φ : LinearVectorGroupHom n m S}
    {X : LinearVectorExtensionBy A n} {Y : LinearVectorExtensionBy A m}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsLinearMorphismOver φ X Y f) : IsMonHom f := h.1

theorem IsLinearMorphismOver.over_A {φ : LinearVectorGroupHom n m S}
    {X : LinearVectorExtensionBy A n} {Y : LinearVectorExtensionBy A m}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsLinearMorphismOver φ X Y f) :
    f ≫ Y.proj = X.proj :=
  IsMorphismOver.over_A h

theorem IsLinearMorphismOver.ker_compat {φ : LinearVectorGroupHom n m S}
    {X : LinearVectorExtensionBy A n} {Y : LinearVectorExtensionBy A m}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsLinearMorphismOver φ X Y f) :
    X.toLinearMessingVectorExtension.toMessingVectorExtension.kerMap
        Y.toLinearMessingVectorExtension.toMessingVectorExtension f
        (IsMorphismOver.over_A h) ≫ Y.kerIso.toGroupSchemeIsoOver.overHom
      = X.kerIso.toGroupSchemeIsoOver.overHom ≫ φ.overHom :=
  IsMorphismOver.ker_compat h

/-- A morphism over `φ` is a morphism over any linear map equal to `φ`. -/
theorem IsLinearMorphismOver.congr_hom {φ ψ : LinearVectorGroupHom n m S} (h : φ = ψ)
    {X : LinearVectorExtensionBy A n} {Y : LinearVectorExtensionBy A m}
    {f : X.E.overObj ⟶ Y.E.overObj} (hf : IsLinearMorphismOver φ X Y f) :
    IsLinearMorphismOver ψ X Y f := h ▸ hf

/-- The identity is a morphism of extensions over the identity linear map. -/
theorem isLinearMorphismOver_id (X : LinearVectorExtensionBy A n) :
    IsLinearMorphismOver (LinearVectorGroupHomOver.id (linVectorGroupOn n S)) X X (𝟙 _) :=
  (isMorphismOver_id X.toVectorExtensionBy).congr_hom (toGroupSchemeHom_id_std n S).symm

/-- **Morphisms of extensions compose**, over the composite of the *linear*
maps of the kernels. -/
theorem IsLinearMorphismOver.comp {φ : LinearVectorGroupHom n m S}
    {ψ : LinearVectorGroupHom m l S} {X : LinearVectorExtensionBy A n}
    {Y : LinearVectorExtensionBy A m} {Z : LinearVectorExtensionBy A l}
    {f : X.E.overObj ⟶ Y.E.overObj} {g : Y.E.overObj ⟶ Z.E.overObj}
    (hf : IsLinearMorphismOver φ X Y f) (hg : IsLinearMorphismOver ψ Y Z g) :
    IsLinearMorphismOver (φ.comp ψ) X Z (f ≫ g) :=
  (IsMorphismOver.comp hf hg).congr_hom (toGroupSchemeHom_comp_std φ ψ).symm

/-! ## 4. Isomorphism classes in the linear category -/

/-- **Isomorphism of vector extensions with the same linear kernel
identification**: a morphism over the identity linear map whose underlying
morphism of total spaces is an isomorphism. -/
def LinearIsoBy (X Y : LinearVectorExtensionBy A n) : Prop :=
  ∃ f : X.E.overObj ⟶ Y.E.overObj,
    IsLinearMorphismOver (LinearVectorGroupHomOver.id (linVectorGroupOn n S)) X Y f ∧ IsIso f

theorem LinearIsoBy.refl (X : LinearVectorExtensionBy A n) : LinearIsoBy X X :=
  ⟨𝟙 _, isLinearMorphismOver_id X, inferInstance⟩

/-- **The inverse of an isomorphism of extensions is an isomorphism of
extensions** in the linear category (proved). -/
theorem IsLinearMorphismOver.inv_of_isIso {X Y : LinearVectorExtensionBy A n}
    {f : X.E.overObj ⟶ Y.E.overObj}
    (hf : IsLinearMorphismOver (LinearVectorGroupHomOver.id (linVectorGroupOn n S)) X Y f)
    [IsIso f] :
    IsLinearMorphismOver (LinearVectorGroupHomOver.id (linVectorGroupOn n S)) Y X (inv f) := by
  have hf' : IsMorphismOver (GroupSchemeHomOver.id (vectorGroupOn n S))
      X.toVectorExtensionBy Y.toVectorExtensionBy f :=
    IsMorphismOver.congr_hom (toGroupSchemeHom_id_std n S) hf
  exact IsMorphismOver.congr_hom (toGroupSchemeHom_id_std n S).symm hf'.inv_of_isIso

theorem LinearIsoBy.symm {X Y : LinearVectorExtensionBy A n} (h : LinearIsoBy X Y) :
    LinearIsoBy Y X := by
  obtain ⟨f, hf, hiso⟩ := h
  haveI := hiso
  exact ⟨inv f, hf.inv_of_isIso, inferInstance⟩

theorem LinearIsoBy.trans {X Y Z : LinearVectorExtensionBy A n} (h : LinearIsoBy X Y)
    (h' : LinearIsoBy Y Z) : LinearIsoBy X Z := by
  obtain ⟨f, hf, hfi⟩ := h
  obtain ⟨g, hg, hgi⟩ := h'
  haveI := hfi; haveI := hgi
  exact ⟨f ≫ g, (hf.comp hg).congr_hom (LinearVectorGroupHomOver.id_comp _), inferInstance⟩

/-- Isomorphism of extensions with a fixed linear kernel identification is an
equivalence relation. -/
def linearExtensionSetoid (A : CommGroupSchemeOver S) (n : Type u) [Finite n] :
    Setoid (LinearVectorExtensionBy A n) where
  r := LinearIsoBy
  iseqv := ⟨LinearIsoBy.refl, LinearIsoBy.symm, LinearIsoBy.trans⟩

/-- **`Ext(A, V(O_S^n))` in the source-correct category**: the actual set of
isomorphism classes of vector extensions of `A` by the vector group
`V(O_S^n)`. -/
def LinearExtVecClass (A : CommGroupSchemeOver S) (n : Type u) [Finite n] : Type (u + 1) :=
  Quotient (linearExtensionSetoid A n)

/-- The class of an actual extension. -/
def linExtClass (X : LinearVectorExtensionBy A n) : LinearExtVecClass A n := Quotient.mk _ X

theorem linExtClass_eq_iff {X Y : LinearVectorExtensionBy A n} :
    linExtClass X = linExtClass Y ↔ LinearIsoBy X Y := Quotient.eq

/-! ## 5. Pushout along a linear map of vector groups -/

/-- **The pushout of a vector extension along a linear map of vector groups**
(Mazur–Messing I §1: `f_*X`), stated by its universal property, now in the
source-correct category: `φ`, `χ` are *linear* maps of vector groups and `Y`,
`Z` are extensions with `O_S`-module kernels. -/
def IsLinearExtensionPushout (φ : LinearVectorGroupHom n m S)
    (X : LinearVectorExtensionBy A n) (Y : LinearVectorExtensionBy A m)
    (u : X.E.overObj ⟶ Y.E.overObj) : Prop :=
  IsLinearMorphismOver φ X Y u ∧
    ∀ (l : Type u) [Finite l] (χ : LinearVectorGroupHom m l S)
      (Z : LinearVectorExtensionBy A l) (w : X.E.overObj ⟶ Z.E.overObj),
      IsLinearMorphismOver (φ.comp χ) X Z w →
      ∃! v : Y.E.overObj ⟶ Z.E.overObj, IsLinearMorphismOver χ Y Z v ∧ u ≫ v = w

/-- **An extension is its own pushout along the identity linear map**
(proved). -/
theorem isLinearExtensionPushout_id (X : LinearVectorExtensionBy A n) :
    IsLinearExtensionPushout (LinearVectorGroupHomOver.id (linVectorGroupOn n S)) X X (𝟙 _) := by
  refine ⟨isLinearMorphismOver_id X, ?_⟩
  intro l _ χ Z w hw
  refine ⟨w, ⟨hw.congr_hom (LinearVectorGroupHomOver.id_comp χ), Category.id_comp _⟩, ?_⟩
  rintro v ⟨-, hv⟩
  rw [← hv, Category.id_comp]

/-- **Pushouts compose** (proved): the pasting law in the linear category. -/
theorem IsLinearExtensionPushout.comp {φ : LinearVectorGroupHom n m S}
    {ψ : LinearVectorGroupHom m l S} {X : LinearVectorExtensionBy A n}
    {Y : LinearVectorExtensionBy A m} {Z : LinearVectorExtensionBy A l}
    {u : X.E.overObj ⟶ Y.E.overObj} {v : Y.E.overObj ⟶ Z.E.overObj}
    (h : IsLinearExtensionPushout φ X Y u) (h' : IsLinearExtensionPushout ψ Y Z v) :
    IsLinearExtensionPushout (φ.comp ψ) X Z (u ≫ v) := by
  refine ⟨h.1.comp h'.1, ?_⟩
  intro l' _ χ W w hw
  obtain ⟨v₁, ⟨hv₁, hv₁u⟩, hu₁⟩ :=
    h.2 l' (ψ.comp χ) W w (hw.congr_hom (LinearVectorGroupHomOver.comp_assoc φ ψ χ))
  obtain ⟨v₂, ⟨hv₂, hv₂v⟩, hu₂⟩ := h'.2 l' χ W v₁ hv₁
  refine ⟨v₂, ⟨hv₂, by rw [Category.assoc, hv₂v, hv₁u]⟩, ?_⟩
  rintro v₃ ⟨hv₃, hv₃u⟩
  refine hu₂ v₃ ⟨hv₃, ?_⟩
  exact hu₁ (v ≫ v₃) ⟨h'.1.comp hv₃, by rw [← Category.assoc, hv₃u]⟩

/-- **Uniqueness of the pushout** (proved). -/
theorem IsLinearExtensionPushout.unique {φ : LinearVectorGroupHom n m S}
    {X : LinearVectorExtensionBy A n} {Y Y' : LinearVectorExtensionBy A m}
    {u : X.E.overObj ⟶ Y.E.overObj} {u' : X.E.overObj ⟶ Y'.E.overObj}
    (h : IsLinearExtensionPushout φ X Y u) (h' : IsLinearExtensionPushout φ X Y' u') :
    LinearIsoBy Y Y' := by
  have hφ : φ.comp (LinearVectorGroupHomOver.id (linVectorGroupOn m S)) = φ :=
    LinearVectorGroupHomOver.comp_id φ
  obtain ⟨v, ⟨hv, hvu⟩, -⟩ :=
    h.2 m (LinearVectorGroupHomOver.id _) Y' u' (h'.1.congr_hom hφ.symm)
  obtain ⟨v', ⟨hv', hv'u⟩, -⟩ :=
    h'.2 m (LinearVectorGroupHomOver.id _) Y u (h.1.congr_hom hφ.symm)
  obtain ⟨w₀, -, huniq⟩ := h.2 m (LinearVectorGroupHomOver.id _) Y u (h.1.congr_hom hφ.symm)
  obtain ⟨w₁, -, huniq'⟩ := h'.2 m (LinearVectorGroupHomOver.id _) Y' u' (h'.1.congr_hom hφ.symm)
  have h1 : v ≫ v' = 𝟙 _ := by
    rw [huniq (v ≫ v') ⟨(hv.comp hv').congr_hom (LinearVectorGroupHomOver.id_comp _), by
        rw [← Category.assoc, hvu, hv'u]⟩,
      huniq (𝟙 _) ⟨isLinearMorphismOver_id Y, Category.comp_id _⟩]
  have h2 : v' ≫ v = 𝟙 _ := by
    rw [huniq' (v' ≫ v) ⟨(hv'.comp hv).congr_hom (LinearVectorGroupHomOver.id_comp _), by
        rw [← Category.assoc, hv'u, hvu]⟩,
      huniq' (𝟙 _) ⟨isLinearMorphismOver_id Y', Category.comp_id _⟩]
  exact ⟨v, hv, ⟨v', h1, h2⟩⟩

/-- **Independence of the pushout of the chosen representative** (proved). -/
theorem IsLinearExtensionPushout.congr_source {φ : LinearVectorGroupHom n m S}
    {X X' : LinearVectorExtensionBy A n} {Y Y' : LinearVectorExtensionBy A m}
    {u : X.E.overObj ⟶ Y.E.overObj} {u' : X'.E.overObj ⟶ Y'.E.overObj}
    (e : LinearIsoBy X X') (h : IsLinearExtensionPushout φ X Y u)
    (h' : IsLinearExtensionPushout φ X' Y' u') : LinearIsoBy Y Y' := by
  obtain ⟨f, hf, hfi⟩ := e
  haveI := hfi
  have hg : IsLinearMorphismOver (LinearVectorGroupHomOver.id (linVectorGroupOn n S)) X' X
      (inv f) := hf.inv_of_isIso
  have hφ : φ.comp (LinearVectorGroupHomOver.id (linVectorGroupOn m S)) = φ :=
    LinearVectorGroupHomOver.comp_id φ
  have hid : (LinearVectorGroupHomOver.id (linVectorGroupOn n S)).comp φ = φ :=
    LinearVectorGroupHomOver.id_comp φ
  obtain ⟨v, ⟨hv, hvu⟩, -⟩ :=
    h.2 m (LinearVectorGroupHomOver.id _) Y' (f ≫ u')
      (((hf.comp h'.1).congr_hom hid).congr_hom hφ.symm)
  obtain ⟨v', ⟨hv', hv'u⟩, -⟩ :=
    h'.2 m (LinearVectorGroupHomOver.id _) Y (inv f ≫ u)
      (((hg.comp h.1).congr_hom hid).congr_hom hφ.symm)
  obtain ⟨w₀, -, huniq⟩ := h.2 m (LinearVectorGroupHomOver.id _) Y u (h.1.congr_hom hφ.symm)
  obtain ⟨w₁, -, huniq'⟩ := h'.2 m (LinearVectorGroupHomOver.id _) Y' u' (h'.1.congr_hom hφ.symm)
  have hfg : f ≫ inv f = 𝟙 _ := by simp
  have hgf : inv f ≫ f = 𝟙 _ := by simp
  have h1 : v ≫ v' = 𝟙 _ := by
    rw [huniq (v ≫ v') ⟨(hv.comp hv').congr_hom (LinearVectorGroupHomOver.id_comp _), by
        rw [← Category.assoc, hvu, Category.assoc, hv'u, ← Category.assoc, hfg,
          Category.id_comp]⟩,
      huniq (𝟙 _) ⟨isLinearMorphismOver_id Y, Category.comp_id _⟩]
  have h2 : v' ≫ v = 𝟙 _ := by
    rw [huniq' (v' ≫ v) ⟨(hv'.comp hv).congr_hom (LinearVectorGroupHomOver.id_comp _), by
        rw [← Category.assoc, hv'u, Category.assoc, hvu, ← Category.assoc, hgf,
          Category.id_comp]⟩,
      huniq' (𝟙 _) ⟨isLinearMorphismOver_id Y', Category.comp_id _⟩]
  exact ⟨v, hv, ⟨v', h1, h2⟩⟩

/-- **Boundary (representability of the pushout of vector extensions), linear
version.**  For every extension `X` of `A` by `V(O_S^n)` and every **linear**
map `φ : V(O_S^n) → V(O_S^m)`, the pushout `φ_*X` exists as an actual extension
of `A` by `V(O_S^m)` with an `O_S`-module kernel.  Nothing assumes it. -/
def LinearVectorExtensionPushoutRepresentability (A : CommGroupSchemeOver S) : Prop :=
  ∀ (n m : Type u) [Finite n] [Finite m] (φ : LinearVectorGroupHom n m S)
    (X : LinearVectorExtensionBy A n),
    ∃ (Y : LinearVectorExtensionBy A m) (u : X.E.overObj ⟶ Y.E.overObj),
      IsLinearExtensionPushout φ X Y u

namespace LinearVectorExtensionPushoutRepresentability

variable (H : LinearVectorExtensionPushoutRepresentability A)

/-- The pushout extension `φ_*X`. -/
def pushoutObj (φ : LinearVectorGroupHom n m S) (X : LinearVectorExtensionBy A n) :
    LinearVectorExtensionBy A m :=
  (H n m φ X).choose

/-- The structural morphism `X → φ_*X`. -/
def pushoutHom (φ : LinearVectorGroupHom n m S) (X : LinearVectorExtensionBy A n) :
    X.E.overObj ⟶ (H.pushoutObj φ X).E.overObj :=
  (H n m φ X).choose_spec.choose

/-- `φ_*X` really is a pushout of `X` along `φ`. -/
theorem isLinearExtensionPushout_pushoutHom (φ : LinearVectorGroupHom n m S)
    (X : LinearVectorExtensionBy A n) :
    IsLinearExtensionPushout φ X (H.pushoutObj φ X) (H.pushoutHom φ X) :=
  (H n m φ X).choose_spec.choose_spec

end LinearVectorExtensionPushoutRepresentability

/-! ## 6. The classifying functor on the linear category -/

/-- **The classifying functor of Mazur–Messing I in the vector-module
variable**, now on the source-correct category: `n ↦ LinearExtVecClass A n`,
with a **linear** map of vector groups acting by pushout. -/
def linExtVecMap (H : LinearVectorExtensionPushoutRepresentability A)
    (φ : LinearVectorGroupHom n m S) : LinearExtVecClass A n → LinearExtVecClass A m :=
  Quotient.map (H.pushoutObj φ) fun _ _ e =>
    IsLinearExtensionPushout.congr_source e (H.isLinearExtensionPushout_pushoutHom φ _)
      (H.isLinearExtensionPushout_pushoutHom φ _)

@[simp] theorem linExtVecMap_linExtClass (H : LinearVectorExtensionPushoutRepresentability A)
    (φ : LinearVectorGroupHom n m S) (X : LinearVectorExtensionBy A n) :
    linExtVecMap H φ (linExtClass X) = linExtClass (H.pushoutObj φ X) := rfl

/-- **Functoriality, identity law** (proved). -/
theorem linExtVecMap_id (H : LinearVectorExtensionPushoutRepresentability A)
    (c : LinearExtVecClass A n) :
    linExtVecMap H (LinearVectorGroupHomOver.id (linVectorGroupOn n S)) c = c := by
  refine Quotient.inductionOn c fun X => ?_
  exact linExtClass_eq_iff.2
    ((H.isLinearExtensionPushout_pushoutHom _ X).unique (isLinearExtensionPushout_id X))

/-- **Functoriality, composition law** (proved). -/
theorem linExtVecMap_comp (H : LinearVectorExtensionPushoutRepresentability A)
    (φ : LinearVectorGroupHom n m S) (ψ : LinearVectorGroupHom m l S)
    (c : LinearExtVecClass A n) :
    linExtVecMap H ψ (linExtVecMap H φ c) = linExtVecMap H (φ.comp ψ) c := by
  refine Quotient.inductionOn c fun X => ?_
  exact linExtClass_eq_iff.2
    (((H.isLinearExtensionPushout_pushoutHom φ X).comp
        (H.isLinearExtensionPushout_pushoutHom ψ (H.pushoutObj φ X))).unique
      (H.isLinearExtensionPushout_pushoutHom (φ.comp ψ) X))

/-! ## 7. The bridge to morphisms of linear Messing extensions

A morphism of extensions over a linear map `φ` of the *identified* kernels is
the same thing as a morphism of `Va3.Dieudonne.Messing.LinearMessingVectorExtension`s,
i.e. one carrying an actual linear morphism of the (unidentified) kernels. -/

/-- The linear morphism of the actual kernels corresponding to a linear map
`φ : V(O_S^n) → V(O_S^m)` under the two kernel identifications. -/
def kerLinearHomOf (φ : LinearVectorGroupHom n m S) (X : LinearVectorExtensionBy A n)
    (Y : LinearVectorExtensionBy A m) : LinearVectorGroupHomOver X.ker Y.ker :=
  X.kerIso.toLinearVectorGroupHomOver.comp
    (φ.comp Y.kerIso.symm.toLinearVectorGroupHomOver)

/-- The morphism of `Over S` underlying `kerLinearHomOf` is the automatically
induced map of kernels (proved). -/
theorem IsLinearMorphismOver.kerLinearHomOf_overHom {φ : LinearVectorGroupHom n m S}
    {X : LinearVectorExtensionBy A n} {Y : LinearVectorExtensionBy A m}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsLinearMorphismOver φ X Y f) :
    (kerLinearHomOf φ X Y).overHom
      = X.toLinearMessingVectorExtension.toMessingVectorExtension.kerMap
          Y.toLinearMessingVectorExtension.toMessingVectorExtension f
          (IsMorphismOver.over_A h) := by
  have hexp : (kerLinearHomOf φ X Y).overHom
      = X.kerIso.toGroupSchemeIsoOver.overHom ≫ φ.overHom ≫
          Y.kerIso.toGroupSchemeIsoOver.symm.overHom := by
    rw [kerLinearHomOf, LinearVectorGroupHomOver.overHom_comp,
      LinearVectorGroupHomOver.overHom_comp, LinearVectorGroupIsoOver.symm_overHom]
    rfl
  rw [hexp, ← Category.assoc, ← h.ker_compat, Category.assoc,
    GroupSchemeIsoOver.overHom_comp_symm]
  simp

/-- **A morphism of extensions over a linear map of the identified kernels is a
morphism of linear Messing extensions** (proved). -/
def IsLinearMorphismOver.toExtensionHom {φ : LinearVectorGroupHom n m S}
    {X : LinearVectorExtensionBy A n} {Y : LinearVectorExtensionBy A m}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsLinearMorphismOver φ X Y f) :
    LinearMessingExtensionHom X.toLinearMessingVectorExtension
      Y.toLinearMessingVectorExtension where
  toHom := f
  isMonHom := h.isMonHom
  over_A := IsMorphismOver.over_A h
  kerHom := kerLinearHomOf φ X Y
  kerHom_compat := by
    rw [show (kerLinearHomOf φ X Y).toGroupSchemeHom.overHom
        = X.toLinearMessingVectorExtension.toMessingVectorExtension.kerMap
            Y.toLinearMessingVectorExtension.toMessingVectorExtension f
            (IsMorphismOver.over_A h) from h.kerLinearHomOf_overHom]
    exact X.toLinearMessingVectorExtension.toMessingVectorExtension.kerMap_comp_incl
      Y.toLinearMessingVectorExtension.toMessingVectorExtension f (IsMorphismOver.over_A h)

/-- The data extracted from a morphism of extensions, in exactly the shape
required by `Va3.Dieudonne.Messing.IsUniversalLinearMessingVectorExtension`. -/
theorem IsLinearMorphismOver.universalData {φ : LinearVectorGroupHom n m S}
    {X : LinearVectorExtensionBy A n} {Y : LinearVectorExtensionBy A m}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsLinearMorphismOver φ X Y f) :
    IsMonHom f ∧ f ≫ Y.proj = X.proj ∧
      ∃ L : LinearVectorGroupHomOver X.ker Y.ker,
        L.toGroupSchemeHom.overHom ≫ Y.incl = X.incl ≫ f :=
  ⟨h.isMonHom, IsMorphismOver.over_A h,
    ⟨h.toExtensionHom.kerHom, h.toExtensionHom.kerHom_compat⟩⟩

/-- **The linear map of vector groups induced on the identified kernels** by a
homomorphism of extensions over `A` carrying an actual linear morphism `L` of
the kernels. -/
def kerVectorGroupHomLin {X : LinearVectorExtensionBy A n} {Y : LinearVectorExtensionBy A m}
    (L : LinearVectorGroupHomOver X.ker Y.ker) : LinearVectorGroupHom n m S :=
  X.kerIso.symm.toLinearVectorGroupHomOver.comp (L.comp Y.kerIso.toLinearVectorGroupHomOver)

/-- **A homomorphism of extensions over `A` whose induced map of kernels is
linear is a morphism of extensions over the linear map it induces on the
identified kernels** (proved). -/
theorem isLinearMorphismOver_kerVectorGroupHomLin {X : LinearVectorExtensionBy A n}
    {Y : LinearVectorExtensionBy A m} (f : X.E.overObj ⟶ Y.E.overObj) [IsMonHom f]
    (hf : f ≫ Y.proj = X.proj) (L : LinearVectorGroupHomOver X.ker Y.ker)
    (hL : L.toGroupSchemeHom.overHom ≫ Y.incl = X.incl ≫ f) :
    IsLinearMorphismOver (kerVectorGroupHomLin L) X Y f := by
  refine ⟨inferInstance, hf, ?_⟩
  have hker : X.toVectorExtensionBy.toMessingVectorExtension.kerMap
      Y.toVectorExtensionBy.toMessingVectorExtension f hf = L.overHom :=
    MessingVectorExtension.kerMap_eq _ _ _ hL
  have hexp : (kerVectorGroupHomLin L (X := X) (Y := Y)).overHom
      = X.kerIso.toGroupSchemeIsoOver.symm.overHom ≫ L.overHom ≫
          Y.kerIso.toGroupSchemeIsoOver.overHom := by
    rw [kerVectorGroupHomLin, LinearVectorGroupHomOver.overHom_comp,
      LinearVectorGroupHomOver.overHom_comp, LinearVectorGroupIsoOver.symm_overHom]
    rfl
  rw [hker]
  show L.overHom ≫ Y.kerIso.toGroupSchemeIsoOver.overHom
      = X.kerIso.toGroupSchemeIsoOver.overHom ≫ (kerVectorGroupHomLin L (X := X) (Y := Y)).overHom
  rw [hexp, ← Category.assoc, GroupSchemeIsoOver.overHom_comp_symm, Category.id_comp]

/-! ## 8. Representability and the universal vector extension -/

/-- **Boundary (short five lemma for vector extensions), linear version.**
Nothing assumes it. -/
def LinearExtensionShortFiveLemma (A : CommGroupSchemeOver S) : Prop :=
  ∀ (m : Type u) [Finite m] (Y Z : LinearVectorExtensionBy A m)
    (v : Y.E.overObj ⟶ Z.E.overObj),
    IsLinearMorphismOver (LinearVectorGroupHomOver.id (linVectorGroupOn m S)) Y Z v → IsIso v

/-- **Representability of the classifying functor by the extension `U`**, in
the source-correct category: for every finite free vector group `V(O_S^m)`,
pushing `U` forward is a bijection from the **linear** maps
`V(O_S^k) → V(O_S^m)` onto `LinearExtVecClass A m`. -/
def LinearExtVecRepresentation (H : LinearVectorExtensionPushoutRepresentability A)
    {k : Type u} [Finite k] (U : LinearVectorExtensionBy A k) : Prop :=
  ∀ (m : Type u) [Finite m],
    Function.Bijective fun φ : LinearVectorGroupHom k m S => linExtVecMap H φ (linExtClass U)

/-- The functor is represented by the vector group `V(O_S^k)`. -/
def LinearVectorExtensionFunctorRepresentedBy
    (H : LinearVectorExtensionPushoutRepresentability A) (k : Type u) [Finite k] : Prop :=
  ∃ U : LinearVectorExtensionBy A k, LinearExtVecRepresentation H U

/-- **(A) A universal linear Messing vector extension represents the
classifying functor** (proved), in the repaired category. -/
theorem linExtVecRepresentation_of_isUniversal
    (H : LinearVectorExtensionPushoutRepresentability A)
    (hfive : LinearExtensionShortFiveLemma A) {k : Type u} [Finite k]
    (U : LinearVectorExtensionBy A k)
    (hU : IsUniversalLinearMessingVectorExtension U.toLinearMessingVectorExtension) :
    LinearExtVecRepresentation H U := by
  intro m _
  constructor
  · intro φ ψ hpq
    obtain ⟨e, he, hei⟩ := linExtClass_eq_iff.1 hpq
    have hφ := H.isLinearExtensionPushout_pushoutHom φ U
    have hψ := H.isLinearExtensionPushout_pushoutHom ψ U
    have h1 : IsLinearMorphismOver φ U (H.pushoutObj ψ U) (H.pushoutHom φ U ≫ e) :=
      (hφ.1.comp he).congr_hom (LinearVectorGroupHomOver.comp_id φ)
    obtain ⟨f₀, -, huniq⟩ := hU (H.pushoutObj ψ U).toLinearMessingVectorExtension
    have heq : H.pushoutHom φ U ≫ e = H.pushoutHom ψ U := by
      rw [huniq _ h1.universalData, huniq _ hψ.1.universalData]
    have hkm : U.toLinearMessingVectorExtension.toMessingVectorExtension.kerMap
          (H.pushoutObj ψ U).toLinearMessingVectorExtension.toMessingVectorExtension
          (H.pushoutHom ψ U) (IsMorphismOver.over_A hψ.1)
        = U.toLinearMessingVectorExtension.toMessingVectorExtension.kerMap
          (H.pushoutObj ψ U).toLinearMessingVectorExtension.toMessingVectorExtension
          (H.pushoutHom φ U ≫ e) (IsMorphismOver.over_A h1) :=
      MessingVectorExtension.kerMap_eq _ _ _ (by
        rw [MessingVectorExtension.kerMap_comp_incl, heq])
    have hcompat : U.kerIso.toGroupSchemeIsoOver.overHom ≫ φ.overHom
        = U.kerIso.toGroupSchemeIsoOver.overHom ≫ ψ.overHom := by
      rw [← h1.ker_compat, ← hψ.1.ker_compat, hkm]
    have hov : φ.overHom = ψ.overHom :=
      (cancel_epi U.kerIso.toGroupSchemeIsoOver.overHom).1 hcompat
    exact LinearVectorGroupHomOver.ext_toHom (congrArg CommaMorphism.left hov)
  · refine fun c => Quotient.inductionOn c fun Z => ?_
    obtain ⟨f, ⟨hfmon, hfA, L, hL⟩, -⟩ := hU Z.toLinearMessingVectorExtension
    haveI := hfmon
    refine ⟨kerVectorGroupHomLin L, ?_⟩
    obtain ⟨v, ⟨hv, -⟩, -⟩ :=
      (H.isLinearExtensionPushout_pushoutHom (kerVectorGroupHomLin L) U).2 m
        (LinearVectorGroupHomOver.id _) Z f
        ((isLinearMorphismOver_kerVectorGroupHomLin f hfA L hL).congr_hom
          (LinearVectorGroupHomOver.comp_id _).symm)
    haveI := hfive m (H.pushoutObj (kerVectorGroupHomLin L) U) Z v hv
    exact linExtClass_eq_iff.2 ⟨v, hv, inferInstance⟩

/-- **Boundary: locally free vector groups are free, in the linear sense.**

This is the *linear* analogue of
`Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree`: an actual `O_S`-module
object which is locally isomorphic, **as a module object**, to `V(O_S^n)` is so
isomorphic globally.  It is false for a general base (a nonfree finite
projective module over a non-local ring gives a counterexample), so it is never
assumed: it appears only as an explicit hypothesis. -/
def LocallyFreeLinearVectorGroupsAreFree (S : Scheme.{u}) : Prop :=
  ∀ V : VectorGroupSchemeOver S, IsLinearVectorGroupLocally V → IsLinearVectorGroup V

/-- **(B) A representing extension is a universal linear Messing vector
extension** (proved, from three explicit inputs: pushouts, rigidity, and
freeness of locally free vector groups over the given base). -/
theorem isUniversalLinear_of_linExtVecRepresentation
    (H : LinearVectorExtensionPushoutRepresentability A)
    (hfree : LocallyFreeLinearVectorGroupsAreFree S) {k : Type u} [Finite k]
    {U : LinearVectorExtensionBy A k} (hrep : LinearExtVecRepresentation H U)
    (hR : VectorExtensionHomRigidity
      U.toLinearMessingVectorExtension.toMessingVectorExtension) :
    IsUniversalLinearMessingVectorExtension U.toLinearMessingVectorExtension := by
  intro Y
  obtain ⟨m, hm, ⟨eker⟩⟩ := hfree Y.ker Y.ker_vec
  haveI := hm
  let Z : LinearVectorExtensionBy A m := ⟨Y, eker⟩
  obtain ⟨φ, hφ⟩ := (hrep m).2 (linExtClass Z)
  obtain ⟨w, hw, hwi⟩ := linExtClass_eq_iff.1 hφ
  have hu := H.isLinearExtensionPushout_pushoutHom φ U
  have hmor : IsLinearMorphismOver φ U Z (H.pushoutHom φ U ≫ w) :=
    (hu.1.comp hw).congr_hom (LinearVectorGroupHomOver.comp_id φ)
  refine ⟨H.pushoutHom φ U ≫ w, hmor.universalData, ?_⟩
  rintro f ⟨hfmon, hfA, -⟩
  exact hom_unique_of_rigidity hR Z.toVectorExtensionBy hfmon hmor.isMonHom hfA
    (IsMorphismOver.over_A hmor)

/-- **Conversely** (proved): a universal linear extension whose kernel is
globally free, together with pushouts and the short five lemma, gives the
representability half in the repaired category. -/
theorem linExtVecRepresentation_of_universal_extension
    (H : LinearVectorExtensionPushoutRepresentability A)
    (hfive : LinearExtensionShortFiveLemma A) {k : Type u} [Finite k]
    (U : LinearVectorExtensionBy A k)
    (hU : IsUniversalLinearMessingVectorExtension U.toLinearMessingVectorExtension) :
    LinearVectorExtensionFunctorRepresentedBy H k :=
  ⟨U, linExtVecRepresentation_of_isUniversal H hfive U hU⟩

end Messing
end Dieudonne
end Va3
