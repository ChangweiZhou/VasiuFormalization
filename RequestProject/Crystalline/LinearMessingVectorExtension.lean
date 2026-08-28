import RequestProject.Crystalline.MessingVectorExtension
import RequestProject.Crystalline.LinearVectorGroupPredicate

/-!
# Messing vector extensions with an actual `O_S`-module kernel (§§8–10)

Informal source references.

* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I §1 and Ch. IV: the universal extension `0 → V(G) → E(G) → G → 0` of a
  group scheme by a **vector group**, and its universal property in the
  category of extensions by vector groups.
* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §1: the category of extensions of `A`
  by vector groups, whose morphisms induce **`O_S`-linear** maps on the
  kernels.

## What this file repairs (round M-CRYS 6D, §§8–10)

`Va3.Dieudonne.Messing.MessingVectorExtension` only knows that its kernel is a
group scheme which is locally isomorphic, *as a group scheme*, to `V(O^n)`; and
`IsUniversalMessingVectorExtension` quantifies over homomorphisms of total
spaces over `A`, whose induced maps on kernels are only known to be
homomorphisms of group schemes.  By
`RequestProject/Crystalline/VectorGroupFrobeniusTest.lean` that is a strictly
larger category than the Mazur–Messing one.

Here the kernel is an actual `O_S`-module object
(`VasiuICM.VectorGroupSchemeOver`), locally free in the linear sense
(`VasiuICM.IsLinearVectorGroupLocally`), and a morphism of extensions carries
an actual **linear** morphism of the kernels.

* `Va3.Dieudonne.Messing.LinearMessingVectorExtension` — the repaired object;
* `Va3.Dieudonne.Messing.LinearMessingVectorExtension.toMessingVectorExtension`
  — the underlying group-only Messing extension;
* `Va3.Dieudonne.Messing.LinearMessingExtensionHom` — the repaired morphisms,
  with `id`, `comp`, and uniqueness of the induced map of kernels;
* `Va3.Dieudonne.Messing.IsUniversalLinearMessingVectorExtension` — the
  repaired universal property, with uniqueness of a universal extension.  The
  old group-only property is kept under the name
  `Va3.Dieudonne.Messing.IsAdditivelyUniversalVectorExtension`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}}

/-! ## 1. The repaired extension object (§8) -/

/-- **A Messing vector extension whose kernel is an actual vector group.**

The data are those of `Va3.Dieudonne.Messing.MessingVectorExtension` — actual
total group scheme, actual categorical kernel, fppf exactness on the right —
except that the kernel is a `VasiuICM.VectorGroupSchemeOver`, i.e. carries an
actual `O_S`-module structure, and is locally free *as a module*
(`VasiuICM.IsLinearVectorGroupLocally`).

No arbitrary predicate `Vec : CommGroupSchemeOver S → Prop` occurs. -/
structure LinearMessingVectorExtension (A : CommGroupSchemeOver S) where
  /-- The total space of the extension. -/
  E : CommGroupSchemeOver S
  /-- The kernel, **with its `O_S`-module structure**. -/
  ker : VectorGroupSchemeOver S
  /-- The kernel is locally free as an `O_S`-module. -/
  ker_vec : IsLinearVectorGroupLocally ker
  /-- The inclusion of the kernel. -/
  incl : ker.toCommGroupSchemeOver.overObj ⟶ E.overObj
  /-- The inclusion is a homomorphism. -/
  incl_isMonHom : IsMonHom incl
  /-- The projection onto `A`. -/
  proj : E.overObj ⟶ A.overObj
  /-- The projection is a homomorphism. -/
  proj_isMonHom : IsMonHom proj
  /-- The composite `ker → E → A` is trivial. -/
  comp_trivial : incl ≫ proj = 1
  /-- Exactness on the right, categorically. -/
  proj_epi : Epi proj
  /-- Exactness in the middle: `incl` realises `ker` as the categorical kernel
  of `proj`. -/
  incl_isKernel : ∀ {Z : Over S} (h : Z ⟶ E.overObj), h ≫ proj = 1 →
    ∃! g : Z ⟶ ker.toCommGroupSchemeOver.overObj, g ≫ incl = h
  /-- Messing exactness on the right, part 1: `proj` is flat. -/
  proj_flat : Flat proj.left
  /-- Messing exactness on the right, part 2: `proj` is surjective. -/
  proj_surjective : Surjective proj.left
  /-- Messing exactness on the right, part 3: `proj` is locally of finite
  presentation. -/
  proj_locallyOfFinitePresentation : LocallyOfFinitePresentation proj.left

attribute [instance] LinearMessingVectorExtension.incl_isMonHom
  LinearMessingVectorExtension.proj_isMonHom LinearMessingVectorExtension.proj_epi
  LinearMessingVectorExtension.proj_flat LinearMessingVectorExtension.proj_surjective
  LinearMessingVectorExtension.proj_locallyOfFinitePresentation

namespace LinearMessingVectorExtension

variable {A : CommGroupSchemeOver S}

/-- **Forgetting the module structure of the kernel**: every source-facing
extension is in particular a group-only Messing extension.  There is no map in
the other direction. -/
def toMessingVectorExtension (X : LinearMessingVectorExtension A) :
    MessingVectorExtension A where
  E := X.E
  ker := X.ker.toCommGroupSchemeOver
  ker_vec := X.ker_vec.isVectorGroupLocally
  incl := X.incl
  incl_isMonHom := X.incl_isMonHom
  proj := X.proj
  proj_isMonHom := X.proj_isMonHom
  comp_trivial := X.comp_trivial
  proj_epi := X.proj_epi
  incl_isKernel := X.incl_isKernel
  proj_flat := X.proj_flat
  proj_surjective := X.proj_surjective
  proj_locallyOfFinitePresentation := X.proj_locallyOfFinitePresentation

@[simp] lemma toMessingVectorExtension_E (X : LinearMessingVectorExtension A) :
    X.toMessingVectorExtension.E = X.E := rfl

@[simp] lemma toMessingVectorExtension_ker (X : LinearMessingVectorExtension A) :
    X.toMessingVectorExtension.ker = X.ker.toCommGroupSchemeOver := rfl

@[simp] lemma toMessingVectorExtension_proj (X : LinearMessingVectorExtension A) :
    X.toMessingVectorExtension.proj = X.proj := rfl

@[simp] lemma toMessingVectorExtension_incl (X : LinearMessingVectorExtension A) :
    X.toMessingVectorExtension.incl = X.incl := rfl

/-- The projection of a source-facing extension is an actual fppf cover. -/
theorem proj_isFppfCover (X : LinearMessingVectorExtension A) :
    IsFppfCoverMorphism X.proj.left :=
  ⟨X.proj_flat, X.proj_surjective, X.proj_locallyOfFinitePresentation⟩

/-- **The induced map of kernels exists and is unique** as a morphism over `S`
(this is the group-level statement; linearity is *not* automatic and is part of
the morphism datum below). -/
theorem existsUnique_kerMap (X Y : LinearMessingVectorExtension A)
    (f : X.E.overObj ⟶ Y.E.overObj) (hf : f ≫ Y.proj = X.proj) :
    ∃! g : X.ker.toCommGroupSchemeOver.overObj ⟶ Y.ker.toCommGroupSchemeOver.overObj,
      g ≫ Y.incl = X.incl ≫ f :=
  Y.incl_isKernel (X.incl ≫ f) (by rw [Category.assoc, hf, X.comp_trivial])

end LinearMessingVectorExtension

/-! ## 2. Morphisms of extensions (§9) -/

/-- **A morphism of Messing vector extensions of `A`** (Mazur–Messing I §1).

An actual homomorphism `f : X.E ⟶ Y.E` of the total spaces over `A`, *together
with* an actual **linear** morphism of the kernels making the left-hand square
commute.  The linearity is part of the datum: a homomorphism of the total
spaces determines the induced map of kernels uniquely as a morphism of schemes
(`uniqueness_kerHom` below), but nothing forces that morphism to be
`O_S`-linear (see the Frobenius test file). -/
structure LinearMessingExtensionHom {A : CommGroupSchemeOver S}
    (X Y : LinearMessingVectorExtension A) where
  /-- The homomorphism of total spaces. -/
  toHom : X.E.overObj ⟶ Y.E.overObj
  /-- It is a homomorphism of group schemes. -/
  isMonHom : IsMonHom toHom
  /-- It is a morphism over `A`. -/
  over_A : toHom ≫ Y.proj = X.proj
  /-- The induced morphism of the kernels, **as vector groups**. -/
  kerHom : LinearVectorGroupHomOver X.ker Y.ker
  /-- The left-hand square commutes. -/
  kerHom_compat : kerHom.toGroupSchemeHom.overHom ≫ Y.incl = X.incl ≫ toHom

attribute [instance] LinearMessingExtensionHom.isMonHom

namespace LinearMessingExtensionHom

variable {A : CommGroupSchemeOver S} {X Y Z : LinearMessingVectorExtension A}

/-- **Uniqueness of the induced map of kernels.**  Two morphisms of extensions
with the same map of total spaces have the same map of kernels (already as
morphisms over `S`, hence a fortiori as linear morphisms). -/
theorem uniqueness_kerHom (f g : LinearMessingExtensionHom X Y)
    (h : f.toHom = g.toHom) : f.kerHom.toHom = g.kerHom.toHom := by
  have hu := X.existsUnique_kerMap Y f.toHom f.over_A
  have h1 : f.kerHom.toGroupSchemeHom.overHom ≫ Y.incl = X.incl ≫ f.toHom :=
    f.kerHom_compat
  have h2 : g.kerHom.toGroupSchemeHom.overHom ≫ Y.incl = X.incl ≫ f.toHom := by
    rw [g.kerHom_compat, h]
  have := hu.unique h1 h2
  exact congrArg CommaMorphism.left this

/-- The identity morphism of extensions. -/
def id (X : LinearMessingVectorExtension A) : LinearMessingExtensionHom X X where
  toHom := 𝟙 _
  isMonHom := inferInstance
  over_A := Category.id_comp _
  kerHom := LinearVectorGroupHomOver.id X.ker
  kerHom_compat := by
    have h : (LinearVectorGroupHomOver.id X.ker).toGroupSchemeHom.overHom = 𝟙 _ := by
      apply Over.OverMorphism.ext
      simp [GroupSchemeHomOver.overHom]
      rfl
    rw [h, Category.id_comp, Category.comp_id]

@[simp] lemma id_toHom (X : LinearMessingVectorExtension A) :
    (LinearMessingExtensionHom.id X).toHom = 𝟙 _ := rfl

/-- **Composition of morphisms of extensions**; linearity of the induced map of
kernels is preserved, because linear morphisms compose. -/
def comp (f : LinearMessingExtensionHom X Y) (g : LinearMessingExtensionHom Y Z) :
    LinearMessingExtensionHom X Z where
  toHom := f.toHom ≫ g.toHom
  isMonHom := by
    haveI := f.isMonHom; haveI := g.isMonHom; infer_instance
  over_A := by rw [Category.assoc, g.over_A, f.over_A]
  kerHom := f.kerHom.comp g.kerHom
  kerHom_compat := by
    have h : (f.kerHom.comp g.kerHom).toGroupSchemeHom.overHom
        = f.kerHom.toGroupSchemeHom.overHom ≫ g.kerHom.toGroupSchemeHom.overHom := by
      apply Over.OverMorphism.ext
      simp [GroupSchemeHomOver.overHom]
      rfl
    rw [h, Category.assoc, g.kerHom_compat, ← Category.assoc, f.kerHom_compat,
      Category.assoc]

@[simp] lemma comp_toHom (f : LinearMessingExtensionHom X Y)
    (g : LinearMessingExtensionHom Y Z) : (f.comp g).toHom = f.toHom ≫ g.toHom := rfl

@[simp] lemma comp_kerHom (f : LinearMessingExtensionHom X Y)
    (g : LinearMessingExtensionHom Y Z) :
    (f.comp g).kerHom = f.kerHom.comp g.kerHom := rfl

/-- **Linearity is preserved by composition**, on the underlying morphisms of
the kernels. -/
theorem comp_kerHom_toHom (f : LinearMessingExtensionHom X Y)
    (g : LinearMessingExtensionHom Y Z) :
    (f.comp g).kerHom.toHom = f.kerHom.toHom ≫ g.kerHom.toHom := rfl

end LinearMessingExtensionHom

/-! ## 3. The repaired universal property (§10) -/

/-- **Messing's universal property in the source-correct category** (round
M-CRYS 6D, §10).

`X` is universal if every Messing vector extension `Y` of `A` *with an actual
`O_S`-module kernel* receives a unique morphism of extensions from `X`: a
unique homomorphism of total spaces over `A` whose induced map of kernels is
`O_S`-linear. -/
def IsUniversalLinearMessingVectorExtension {A : CommGroupSchemeOver S}
    (X : LinearMessingVectorExtension A) : Prop :=
  ∀ Y : LinearMessingVectorExtension A,
    ∃! f : X.E.overObj ⟶ Y.E.overObj,
      IsMonHom f ∧ f ≫ Y.proj = X.proj ∧
        ∃ L : LinearVectorGroupHomOver X.ker Y.ker,
          L.toGroupSchemeHom.overHom ≫ Y.incl = X.incl ≫ f

/-- **The old, group-only universal property**, retained under an explicit
name: it quantifies over group-only Messing extensions and imposes nothing on
the kernels beyond the existence of the (automatic) induced morphism of
schemes.  It is *not* the Mazur–Messing property. -/
def IsAdditivelyUniversalVectorExtension {A : CommGroupSchemeOver S}
    (X : MessingVectorExtension A) : Prop :=
  IsUniversalMessingVectorExtension X

/-- A morphism of extensions out of a universal extension is the unique one. -/
theorem IsUniversalLinearMessingVectorExtension.hom_unique
    {A : CommGroupSchemeOver S} {X : LinearMessingVectorExtension A}
    (hX : IsUniversalLinearMessingVectorExtension X)
    (Y : LinearMessingVectorExtension A) (f g : LinearMessingExtensionHom X Y) :
    f.toHom = g.toHom := by
  obtain ⟨_, _, hu⟩ := hX Y
  rw [hu f.toHom ⟨f.isMonHom, f.over_A, ⟨f.kerHom, f.kerHom_compat⟩⟩,
    hu g.toHom ⟨g.isMonHom, g.over_A, ⟨g.kerHom, g.kerHom_compat⟩⟩]

/-- **Uniqueness of the universal extension in the repaired category** (§10).

Two universal extensions of the same `A` are canonically isomorphic, by the
standard universal-object argument, now run in the category of extensions whose
morphisms are linear on the kernels. -/
theorem isUniversalLinearMessingVectorExtension_unique_iso {A : CommGroupSchemeOver S}
    {X Y : LinearMessingVectorExtension A}
    (hX : IsUniversalLinearMessingVectorExtension X)
    (hY : IsUniversalLinearMessingVectorExtension Y) :
    ∃ f : X.E.overObj ⟶ Y.E.overObj, ∃ g : Y.E.overObj ⟶ X.E.overObj,
      IsMonHom f ∧ IsMonHom g ∧ f ≫ Y.proj = X.proj ∧ g ≫ X.proj = Y.proj ∧
        f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  obtain ⟨f, ⟨hfmon, hf, Lf, hLf⟩, huf⟩ := hX Y
  obtain ⟨g, ⟨hgmon, hg, Lg, hLg⟩, hug⟩ := hY X
  have hid : ∀ (Z : LinearMessingVectorExtension A),
      (LinearVectorGroupHomOver.id Z.ker).toGroupSchemeHom.overHom = 𝟙 _ := by
    intro Z
    apply Over.OverMorphism.ext
    simp [GroupSchemeHomOver.overHom]
    rfl
  have hcomp : ∀ {U V W : VectorGroupSchemeOver S} (L : LinearVectorGroupHomOver U V)
      (L' : LinearVectorGroupHomOver V W),
      (L.comp L').toGroupSchemeHom.overHom
        = L.toGroupSchemeHom.overHom ≫ L'.toGroupSchemeHom.overHom := by
    intro U V W L L'
    apply Over.OverMorphism.ext
    simp [GroupSchemeHomOver.overHom]
    rfl
  refine ⟨f, g, hfmon, hgmon, hf, hg, ?_, ?_⟩
  · obtain ⟨_, _, hu⟩ := hX X
    rw [hu (f ≫ g) ⟨by haveI := hfmon; haveI := hgmon; infer_instance,
        by rw [Category.assoc, hg, hf],
        ⟨Lf.comp Lg, by
          rw [hcomp, Category.assoc, hLg, ← Category.assoc, hLf, Category.assoc]⟩⟩,
      hu (𝟙 _) ⟨inferInstance, Category.id_comp _,
        ⟨LinearVectorGroupHomOver.id X.ker, by rw [hid, Category.id_comp, Category.comp_id]⟩⟩]
  · obtain ⟨_, _, hu⟩ := hY Y
    rw [hu (g ≫ f) ⟨by haveI := hfmon; haveI := hgmon; infer_instance,
        by rw [Category.assoc, hf, hg],
        ⟨Lg.comp Lf, by
          rw [hcomp, Category.assoc, hLf, ← Category.assoc, hLg, Category.assoc]⟩⟩,
      hu (𝟙 _) ⟨inferInstance, Category.id_comp _,
        ⟨LinearVectorGroupHomOver.id Y.ker, by rw [hid, Category.id_comp, Category.comp_id]⟩⟩]

/-- **Existence boundary in the repaired category.**  Messing's theorem asserts
that a universal extension exists; it is not proved here and nothing assumes
it. -/
def LinearMessingUniversalVectorExtensionExistsStatement (A : CommGroupSchemeOver S) : Prop :=
  ∃ X : LinearMessingVectorExtension A, IsUniversalLinearMessingVectorExtension X

end Messing
end Dieudonne
end Va3
