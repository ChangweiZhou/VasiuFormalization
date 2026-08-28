import RequestProject.Crystalline.VectorExtensionClassification

/-!
# Classification of vector extensions in the **locally free** vector-group category

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I: the category of extensions of a
  commutative group scheme `A` by a **vector group** `V(M)` with `M` a finite
  locally free `O_S`-module, morphisms of extensions, the pushout of an
  extension along a linear map of vector groups, and the classifying functor
  `V ↦ Ext(A, V)`; the universal extension is the object representing it.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I and IV: the universal extension `0 → V(K) → E(A) → A → 0`; the kernel
  of an extension is a vector group in the finite **locally free** sense.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2.

## Why this file exists (round M-CRYS 6D)

Round M-CRYS 6C
(`RequestProject/Crystalline/VectorExtensionClassification.lean`) built the
classification functor indexed by the finite **free** vector groups
`V(O_S^n)`.  Messing's source-facing category is larger: the kernel of a
`MessingVectorExtension` is only known to be a vector group in the intrinsic,
finite **locally free** sense `VasiuICM.IsVectorGroupLocally`.  Round 6C
bridged the two categories with the proposition

```text
LocallyFreeVectorGroupsAreFree S :
  ∀ G, IsVectorGroupLocally G → IsVectorGroup G,
```

which is **false over a general base scheme** and therefore may not appear in a
final existence theorem.  This file removes that bridge by redoing the whole
classification with the actual source-facing objects:

```text
K : LocallyFreeVectorGroup S   =   (G : CommGroupSchemeOver S) + IsVectorGroupLocally G
```

and *actual* morphisms `GroupSchemeHomOver K.toGroup V.toGroup` — no matrices,
no module homomorphisms, no `V(M)` symmetric-algebra construction (none is
needed: the objects used are the group schemes the project already has).

Contents.

1. `LocallyFreeVectorGroup`, `LocallyFreeVectorGroupHom` — the source-facing
   vector-group category (§1).
2. `VectorExtensionByGroup A K` — a Messing extension with an actual
   identification of its kernel with `K` (§2).
3. `IsMorphismOverLF`, `IsoByLF`, `extensionSetoidLF`, `ExtVecClassLF` — the
   groupoid of extensions and the actual quotient (§§3–4).
4. `IsExtensionPushoutLF` with proved identity, pasting, uniqueness and
   independence of the representative; the isolated existence boundary
   `VectorExtensionPushoutRepresentabilityLocallyFree` (§5).
5. `extVecMapLF` with proved `extVecMapLF_id`, `extVecMapLF_comp` (§6).
6. `ExtVecRepresentationLocallyFree` and **both** directions of its equivalence
   with Messing's universal property (§§7–8).  The direction
   representability → universality is proved **without**
   `LocallyFreeVectorGroupsAreFree`: an arbitrary Messing extension `Y` enters
   the classification through its own kernel `Y.ker` and
   `Y.ker_isVectorGroupLocally`.
7. `MazurMessingRepresentabilityTheoremLocallyFree` — the corrected remaining
   classical theorem (§9).
8. Adapters showing the finite-free development of round 6C is exactly the
   specialization of this one to free kernels (§10).

The rigidity hypothesis `VectorExtensionHomRigidityLocallyFree` is carried
explicitly and is marked as an **intermediate** input, to be minimised or
eliminated in round M-CRYS 6F.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}}

/-! ## 1. The source-facing vector-group category

The objects are the actual finite locally free vector groups over `S`: a
commutative group scheme together with a proof that it is a vector group in the
intrinsic Zariski-local sense used by `MessingVectorExtension`.  The morphisms
are actual homomorphisms of group schemes over `S`. -/

/-- **A finite locally free vector group over `S`** (Mazur–Messing I,
Messing LNM 264 Ch. I: the group scheme `V(M)` of a finite locally free
`O_S`-module `M`), packaged as an actual object: a commutative group scheme
over `S` which is a vector group in the intrinsic locally free sense
`VasiuICM.IsVectorGroupLocally`.

This is exactly the class in which the kernel of a `MessingVectorExtension`
lives (`MessingVectorExtension.ker_isVectorGroupLocally`); no global freeness
is assumed anywhere. -/
structure LocallyFreeVectorGroup (S : Scheme.{u}) where
  /-- The underlying commutative group scheme over `S`. -/
  toGroup : CommGroupSchemeOver S
  /-- It is a vector group in the finite locally free (Zariski-local) sense. -/
  isVectorGroupLocally : IsVectorGroupLocally toGroup

/-- **A linear map of locally free vector groups**: an actual homomorphism of
group schemes over `S`.  (Mazur–Messing I: the classifying functor is covariant
in the vector group along such maps.) -/
abbrev LocallyFreeVectorGroupHom (K V : LocallyFreeVectorGroup S) :=
  GroupSchemeHomOver K.toGroup V.toGroup

namespace LocallyFreeVectorGroup

/-- The identity linear map of a locally free vector group. -/
abbrev idHom (K : LocallyFreeVectorGroup S) : LocallyFreeVectorGroupHom K K :=
  GroupSchemeHomOver.id K.toGroup

end LocallyFreeVectorGroup

/-! ## 2. Extensions with a fixed locally free kernel -/

/-- **A vector extension of `A` with kernel identified with the locally free
vector group `K`** (Mazur–Messing I: an object of `Ext(A, K)`).

The datum is an actual `MessingVectorExtension` (fppf-exact, locally free
kernel) together with an *actual isomorphism of group schemes over `S`* between
its kernel and `K`.  This is the source-faithful analogue of round 6C's
`VectorExtensionBy A n`, with the finite free vector group `V(O_S^n)` replaced
by an arbitrary object of the actual source category. -/
structure VectorExtensionByGroup (A : CommGroupSchemeOver S)
    (K : LocallyFreeVectorGroup S) where
  /-- The underlying actual Messing vector extension of `A`. -/
  toMessingVectorExtension : MessingVectorExtension A
  /-- The identification of its kernel with `K`, as an actual isomorphism of
  group schemes over `S`. -/
  kerIso : GroupSchemeIsoOver toMessingVectorExtension.ker K.toGroup

namespace VectorExtensionByGroup

variable {A : CommGroupSchemeOver S} {K V L : LocallyFreeVectorGroup S}

/-- The total space of the extension. -/
abbrev E (X : VectorExtensionByGroup A K) : CommGroupSchemeOver S :=
  X.toMessingVectorExtension.E

/-- The kernel group scheme of the extension. -/
abbrev ker (X : VectorExtensionByGroup A K) : CommGroupSchemeOver S :=
  X.toMessingVectorExtension.ker

/-- The projection `E → A` of the extension. -/
abbrev proj (X : VectorExtensionByGroup A K) : X.E.overObj ⟶ A.overObj :=
  X.toMessingVectorExtension.proj

/-- The kernel inclusion of the extension. -/
abbrev incl (X : VectorExtensionByGroup A K) : X.ker.overObj ⟶ X.E.overObj :=
  X.toMessingVectorExtension.incl

end VectorExtensionByGroup

/-! ## 3. Morphisms of extensions over a linear map of locally free vector
groups -/

variable {A : CommGroupSchemeOver S} {K V L : LocallyFreeVectorGroup S}

/-- **A morphism of vector extensions lying over the linear map `φ` of locally
free vector groups** (Mazur–Messing I).

Exactly the round-6C notion `IsMorphismOver`, with the finite free kernels
replaced by actual locally free vector groups: `f` is a homomorphism of group
schemes, it commutes with the projections to `A`, and the automatically induced
map of kernels (`MessingVectorExtension.kerMap`) is `φ` under the two kernel
identifications. -/
def IsMorphismOverLF (φ : LocallyFreeVectorGroupHom K V)
    (X : VectorExtensionByGroup A K) (Y : VectorExtensionByGroup A V)
    (f : X.E.overObj ⟶ Y.E.overObj) : Prop :=
  IsMonHom f ∧ ∃ hA : f ≫ Y.proj = X.proj,
    X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f hA ≫ Y.kerIso.overHom
      = X.kerIso.overHom ≫ φ.overHom

theorem IsMorphismOverLF.isMonHom {φ : LocallyFreeVectorGroupHom K V}
    {X : VectorExtensionByGroup A K} {Y : VectorExtensionByGroup A V}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsMorphismOverLF φ X Y f) : IsMonHom f := h.1

theorem IsMorphismOverLF.over_A {φ : LocallyFreeVectorGroupHom K V}
    {X : VectorExtensionByGroup A K} {Y : VectorExtensionByGroup A V}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsMorphismOverLF φ X Y f) :
    f ≫ Y.proj = X.proj := h.2.choose

theorem IsMorphismOverLF.ker_compat {φ : LocallyFreeVectorGroupHom K V}
    {X : VectorExtensionByGroup A K} {Y : VectorExtensionByGroup A V}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsMorphismOverLF φ X Y f) :
    X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f h.over_A ≫ Y.kerIso.overHom
      = X.kerIso.overHom ≫ φ.overHom := h.2.choose_spec

/-- The identity is a morphism of extensions over the identity linear map. -/
theorem isMorphismOverLF_id (X : VectorExtensionByGroup A K) :
    IsMorphismOverLF K.idHom X X (𝟙 _) := by
  refine ⟨inferInstance, Category.id_comp _, ?_⟩
  rw [MessingVectorExtension.kerMap_id]
  simp

/-- **Morphisms of extensions compose**, over the composite of the linear maps
of the kernels. -/
theorem IsMorphismOverLF.comp {φ : LocallyFreeVectorGroupHom K V}
    {ψ : LocallyFreeVectorGroupHom V L} {X : VectorExtensionByGroup A K}
    {Y : VectorExtensionByGroup A V} {Z : VectorExtensionByGroup A L}
    {f : X.E.overObj ⟶ Y.E.overObj} {g : Y.E.overObj ⟶ Z.E.overObj}
    (hf : IsMorphismOverLF φ X Y f) (hg : IsMorphismOverLF ψ Y Z g) :
    IsMorphismOverLF (φ.comp ψ) X Z (f ≫ g) := by
  haveI := hf.isMonHom
  haveI := hg.isMonHom
  refine ⟨inferInstance, by rw [Category.assoc, hg.over_A, hf.over_A], ?_⟩
  rw [MessingVectorExtension.kerMap_comp (hf := hf.over_A) (hg := hg.over_A),
    Category.assoc, hg.ker_compat, ← Category.assoc, hf.ker_compat, Category.assoc,
    GroupSchemeHomOver.overHom_comp]

/-- A morphism over `φ` is a morphism over any linear map equal to `φ`. -/
theorem IsMorphismOverLF.congr_hom {φ ψ : LocallyFreeVectorGroupHom K V} (h : φ = ψ)
    {X : VectorExtensionByGroup A K} {Y : VectorExtensionByGroup A V}
    {f : X.E.overObj ⟶ Y.E.overObj} (hf : IsMorphismOverLF φ X Y f) :
    IsMorphismOverLF ψ X Y f := h ▸ hf

/-! ## 4. Isomorphism classes -/

/-- **Isomorphism of vector extensions with the same locally free kernel
identification**: a morphism over the identity of the kernel whose underlying
morphism of total spaces is an isomorphism. -/
def IsoByLF (X Y : VectorExtensionByGroup A K) : Prop :=
  ∃ f : X.E.overObj ⟶ Y.E.overObj, IsMorphismOverLF K.idHom X Y f ∧ IsIso f

theorem IsoByLF.refl (X : VectorExtensionByGroup A K) : IsoByLF X X :=
  ⟨𝟙 _, isMorphismOverLF_id X, inferInstance⟩

/-- **The inverse of an isomorphism of extensions is an isomorphism of
extensions** (proved). -/
theorem IsMorphismOverLF.inv_of_isIso {X Y : VectorExtensionByGroup A K}
    {f : X.E.overObj ⟶ Y.E.overObj} (hf : IsMorphismOverLF K.idHom X Y f) [IsIso f] :
    IsMorphismOverLF K.idHom Y X (inv f) := by
  haveI := hf.isMonHom
  have hAinv : inv f ≫ X.proj = Y.proj := by
    rw [IsIso.inv_comp_eq, hf.over_A]
  refine ⟨?_, hAinv, ?_⟩
  · have : IsMonHom (asIso f).inv := inferInstance
    exact this
  · have hcomp : Y.toMessingVectorExtension.kerMap X.toMessingVectorExtension (inv f) hAinv ≫
        X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f hf.over_A = 𝟙 _ := by
      rw [← MessingVectorExtension.kerMap_comp (hf := hAinv) (hg := hf.over_A)]
      exact MessingVectorExtension.kerMap_eq _ _ (𝟙 _) (by simp)
    have hk := hf.ker_compat
    simp only [LocallyFreeVectorGroup.idHom, GroupSchemeHomOver.overHom_id,
      Category.comp_id] at hk ⊢
    rw [← hk, ← Category.assoc, hcomp, Category.id_comp]

theorem IsoByLF.symm {X Y : VectorExtensionByGroup A K} (h : IsoByLF X Y) : IsoByLF Y X := by
  obtain ⟨f, hf, hiso⟩ := h
  haveI := hiso
  exact ⟨inv f, hf.inv_of_isIso, inferInstance⟩

theorem IsoByLF.trans {X Y Z : VectorExtensionByGroup A K} (h : IsoByLF X Y)
    (h' : IsoByLF Y Z) : IsoByLF X Z := by
  obtain ⟨f, hf, hfi⟩ := h
  obtain ⟨g, hg, hgi⟩ := h'
  haveI := hfi; haveI := hgi
  exact ⟨f ≫ g, (hf.comp hg).congr_hom (GroupSchemeHomOver.id_comp _), inferInstance⟩

/-- Isomorphism of extensions with a fixed locally free kernel is an
equivalence relation. -/
def extensionSetoidLF (A : CommGroupSchemeOver S) (K : LocallyFreeVectorGroup S) :
    Setoid (VectorExtensionByGroup A K) where
  r := IsoByLF
  iseqv := ⟨IsoByLF.refl, IsoByLF.symm, IsoByLF.trans⟩

/-- **The set of isomorphism classes of vector extensions of `A` by the locally
free vector group `K`**: `Ext(A, K)` of Mazur–Messing I, as an actual quotient
of the actual groupoid of extensions. -/
def ExtVecClassLF (A : CommGroupSchemeOver S) (K : LocallyFreeVectorGroup S) :=
  Quotient (extensionSetoidLF A K)

/-- The class of an actual extension. -/
def extClassLF (X : VectorExtensionByGroup A K) : ExtVecClassLF A K := Quotient.mk _ X

theorem extClassLF_eq_iff {X Y : VectorExtensionByGroup A K} :
    extClassLF X = extClassLF Y ↔ IsoByLF X Y := Quotient.eq

/-! ## 5. Pushout along a linear map of locally free vector groups -/

/-- **The pushout of a vector extension along a linear map of locally free
vector groups** (Mazur–Messing I: `φ_*X`), stated by its universal property, in
the fibered form which makes pushouts compose. -/
def IsExtensionPushoutLF (φ : LocallyFreeVectorGroupHom K V)
    (X : VectorExtensionByGroup A K) (Y : VectorExtensionByGroup A V)
    (u : X.E.overObj ⟶ Y.E.overObj) : Prop :=
  IsMorphismOverLF φ X Y u ∧
    ∀ (L : LocallyFreeVectorGroup S) (χ : LocallyFreeVectorGroupHom V L)
      (Z : VectorExtensionByGroup A L) (w : X.E.overObj ⟶ Z.E.overObj),
      IsMorphismOverLF (φ.comp χ) X Z w →
      ∃! v : Y.E.overObj ⟶ Z.E.overObj, IsMorphismOverLF χ Y Z v ∧ u ≫ v = w

/-- **An extension is its own pushout along the identity linear map** (proved). -/
theorem isExtensionPushoutLF_id (X : VectorExtensionByGroup A K) :
    IsExtensionPushoutLF K.idHom X X (𝟙 _) := by
  refine ⟨isMorphismOverLF_id X, ?_⟩
  intro L χ Z w hw
  refine ⟨w, ⟨hw.congr_hom (GroupSchemeHomOver.id_comp χ), Category.id_comp _⟩, ?_⟩
  rintro v ⟨-, hv⟩
  rw [← hv, Category.id_comp]

/-- **Pushouts compose** (proved): the pasting law that makes the classifying
functor of §6 functorial. -/
theorem IsExtensionPushoutLF.comp {φ : LocallyFreeVectorGroupHom K V}
    {ψ : LocallyFreeVectorGroupHom V L} {X : VectorExtensionByGroup A K}
    {Y : VectorExtensionByGroup A V} {Z : VectorExtensionByGroup A L}
    {u : X.E.overObj ⟶ Y.E.overObj} {v : Y.E.overObj ⟶ Z.E.overObj}
    (h : IsExtensionPushoutLF φ X Y u) (h' : IsExtensionPushoutLF ψ Y Z v) :
    IsExtensionPushoutLF (φ.comp ψ) X Z (u ≫ v) := by
  refine ⟨h.1.comp h'.1, ?_⟩
  intro L' χ W w hw
  obtain ⟨v₁, ⟨hv₁, hv₁u⟩, hu₁⟩ :=
    h.2 L' (ψ.comp χ) W w (hw.congr_hom (GroupSchemeHomOver.comp_assoc φ ψ χ))
  obtain ⟨v₂, ⟨hv₂, hv₂v⟩, hu₂⟩ := h'.2 L' χ W v₁ hv₁
  refine ⟨v₂, ⟨hv₂, by rw [Category.assoc, hv₂v, hv₁u]⟩, ?_⟩
  rintro v₃ ⟨hv₃, hv₃u⟩
  refine hu₂ v₃ ⟨hv₃, ?_⟩
  exact hu₁ (v ≫ v₃) ⟨h'.1.comp hv₃, by rw [← Category.assoc, hv₃u]⟩

/-- **Uniqueness of the pushout** (proved). -/
theorem IsExtensionPushoutLF.unique {φ : LocallyFreeVectorGroupHom K V}
    {X : VectorExtensionByGroup A K} {Y Y' : VectorExtensionByGroup A V}
    {u : X.E.overObj ⟶ Y.E.overObj} {u' : X.E.overObj ⟶ Y'.E.overObj}
    (h : IsExtensionPushoutLF φ X Y u) (h' : IsExtensionPushoutLF φ X Y' u') :
    IsoByLF Y Y' := by
  have hφ : φ.comp V.idHom = φ := GroupSchemeHomOver.comp_id φ
  obtain ⟨v, ⟨hv, hvu⟩, -⟩ := h.2 V V.idHom Y' u' (h'.1.congr_hom hφ.symm)
  obtain ⟨v', ⟨hv', hv'u⟩, -⟩ := h'.2 V V.idHom Y u (h.1.congr_hom hφ.symm)
  obtain ⟨w₀, -, huniq⟩ := h.2 V V.idHom Y u (h.1.congr_hom hφ.symm)
  obtain ⟨w₁, -, huniq'⟩ := h'.2 V V.idHom Y' u' (h'.1.congr_hom hφ.symm)
  have h1 : v ≫ v' = 𝟙 _ := by
    rw [huniq (v ≫ v') ⟨(hv.comp hv').congr_hom (GroupSchemeHomOver.id_comp _), by
        rw [← Category.assoc, hvu, hv'u]⟩,
      huniq (𝟙 _) ⟨isMorphismOverLF_id Y, Category.comp_id _⟩]
  have h2 : v' ≫ v = 𝟙 _ := by
    rw [huniq' (v' ≫ v) ⟨(hv'.comp hv).congr_hom (GroupSchemeHomOver.id_comp _), by
        rw [← Category.assoc, hv'u, hvu]⟩,
      huniq' (𝟙 _) ⟨isMorphismOverLF_id Y', Category.comp_id _⟩]
  exact ⟨v, hv, ⟨v', h1, h2⟩⟩

/-- **Independence of the pushout of the chosen representative** (proved). -/
theorem IsExtensionPushoutLF.congr_source {φ : LocallyFreeVectorGroupHom K V}
    {X X' : VectorExtensionByGroup A K} {Y Y' : VectorExtensionByGroup A V}
    {u : X.E.overObj ⟶ Y.E.overObj} {u' : X'.E.overObj ⟶ Y'.E.overObj}
    (e : IsoByLF X X') (h : IsExtensionPushoutLF φ X Y u)
    (h' : IsExtensionPushoutLF φ X' Y' u') : IsoByLF Y Y' := by
  obtain ⟨f, hf, hfi⟩ := e
  haveI := hfi
  have hg : IsMorphismOverLF K.idHom X' X (inv f) := hf.inv_of_isIso
  have hφ : φ.comp V.idHom = φ := GroupSchemeHomOver.comp_id φ
  have hid : K.idHom.comp φ = φ := GroupSchemeHomOver.id_comp φ
  obtain ⟨v, ⟨hv, hvu⟩, -⟩ :=
    h.2 V V.idHom Y' (f ≫ u') (((hf.comp h'.1).congr_hom hid).congr_hom hφ.symm)
  obtain ⟨v', ⟨hv', hv'u⟩, -⟩ :=
    h'.2 V V.idHom Y (inv f ≫ u) (((hg.comp h.1).congr_hom hid).congr_hom hφ.symm)
  obtain ⟨w₀, -, huniq⟩ := h.2 V V.idHom Y u (h.1.congr_hom hφ.symm)
  obtain ⟨w₁, -, huniq'⟩ := h'.2 V V.idHom Y' u' (h'.1.congr_hom hφ.symm)
  have hfg : f ≫ inv f = 𝟙 _ := by simp
  have hgf : inv f ≫ f = 𝟙 _ := by simp
  have h1 : v ≫ v' = 𝟙 _ := by
    rw [huniq (v ≫ v') ⟨(hv.comp hv').congr_hom (GroupSchemeHomOver.id_comp _), by
        rw [← Category.assoc, hvu, Category.assoc, hv'u, ← Category.assoc, hfg,
          Category.id_comp]⟩,
      huniq (𝟙 _) ⟨isMorphismOverLF_id Y, Category.comp_id _⟩]
  have h2 : v' ≫ v = 𝟙 _ := by
    rw [huniq' (v' ≫ v) ⟨(hv'.comp hv).congr_hom (GroupSchemeHomOver.id_comp _), by
        rw [← Category.assoc, hv'u, Category.assoc, hvu, ← Category.assoc, hgf,
          Category.id_comp]⟩,
      huniq' (𝟙 _) ⟨isMorphismOverLF_id Y', Category.comp_id _⟩]
  exact ⟨v, hv, ⟨v', h1, h2⟩⟩

/-- **Boundary (representability of the pushout of vector extensions, locally
free category).**

For every extension `X` of `A` by a locally free vector group `K` and every
linear map `φ : K → V` of locally free vector groups, the pushout `φ_*X` exists
as an actual extension of `A` by `V`.

Classically this is the contracted product `X.E ×^K V` — the `V`-torsor over `A`
associated with the `K`-torsor `X.E → A` through `φ`.  It is constructed in
round M-CRYS 6E; here it is isolated as one exact statement, and nothing
assumes it. -/
def VectorExtensionPushoutRepresentabilityLocallyFree (A : CommGroupSchemeOver S) : Prop :=
  ∀ (K V : LocallyFreeVectorGroup S) (φ : LocallyFreeVectorGroupHom K V)
    (X : VectorExtensionByGroup A K),
    ∃ (Y : VectorExtensionByGroup A V) (u : X.E.overObj ⟶ Y.E.overObj),
      IsExtensionPushoutLF φ X Y u

namespace VectorExtensionPushoutRepresentabilityLocallyFree

variable (H : VectorExtensionPushoutRepresentabilityLocallyFree A)

/-- The pushout extension `φ_*X`, chosen by the pushout-representability
hypothesis. -/
def pushoutObj (φ : LocallyFreeVectorGroupHom K V) (X : VectorExtensionByGroup A K) :
    VectorExtensionByGroup A V :=
  (H K V φ X).choose

/-- The structural morphism `X → φ_*X` of the pushout. -/
def pushoutHom (φ : LocallyFreeVectorGroupHom K V) (X : VectorExtensionByGroup A K) :
    X.E.overObj ⟶ (H.pushoutObj φ X).E.overObj :=
  (H K V φ X).choose_spec.choose

/-- `φ_*X` really is a pushout of `X` along `φ`. -/
theorem isExtensionPushoutLF_pushoutHom (φ : LocallyFreeVectorGroupHom K V)
    (X : VectorExtensionByGroup A K) :
    IsExtensionPushoutLF φ X (H.pushoutObj φ X) (H.pushoutHom φ X) :=
  (H K V φ X).choose_spec.choose_spec

end VectorExtensionPushoutRepresentabilityLocallyFree

/-! ## 6. The classifying functor on the locally free category -/

/-- **The classifying functor of Mazur–Messing I in the locally free
vector-group variable**: `K ↦ ExtVecClassLF A K = Ext(A, K)`, with a linear map
of locally free vector groups acting by **pushout**. -/
def extVecMapLF (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (φ : LocallyFreeVectorGroupHom K V) : ExtVecClassLF A K → ExtVecClassLF A V :=
  Quotient.map (H.pushoutObj φ) fun _ _ e =>
    IsExtensionPushoutLF.congr_source e (H.isExtensionPushoutLF_pushoutHom φ _)
      (H.isExtensionPushoutLF_pushoutHom φ _)

@[simp] theorem extVecMapLF_extClassLF (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (φ : LocallyFreeVectorGroupHom K V) (X : VectorExtensionByGroup A K) :
    extVecMapLF H φ (extClassLF X) = extClassLF (H.pushoutObj φ X) := rfl

/-- **Functoriality, identity law** (proved). -/
theorem extVecMapLF_id (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (c : ExtVecClassLF A K) : extVecMapLF H K.idHom c = c := by
  refine Quotient.inductionOn c fun X => ?_
  exact extClassLF_eq_iff.2
    ((H.isExtensionPushoutLF_pushoutHom _ X).unique (isExtensionPushoutLF_id X))

/-- **Functoriality, composition law** (proved). -/
theorem extVecMapLF_comp (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (φ : LocallyFreeVectorGroupHom K V) (ψ : LocallyFreeVectorGroupHom V L)
    (c : ExtVecClassLF A K) :
    extVecMapLF H ψ (extVecMapLF H φ c) = extVecMapLF H (φ.comp ψ) c := by
  refine Quotient.inductionOn c fun X => ?_
  exact extClassLF_eq_iff.2
    (((H.isExtensionPushoutLF_pushoutHom φ X).comp
        (H.isExtensionPushoutLF_pushoutHom ψ (H.pushoutObj φ X))).unique
      (H.isExtensionPushoutLF_pushoutHom (φ.comp ψ) X))

/-! ## 7. Representability in the locally free category -/

/-- **The linear map of locally free vector groups induced on the kernels** by a
homomorphism of extensions over `A`. -/
def kerVectorGroupHomLF {U : VectorExtensionByGroup A K} {Z : VectorExtensionByGroup A V}
    (f : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f] (hf : f ≫ Z.proj = U.proj) :
    LocallyFreeVectorGroupHom K V :=
  (U.kerIso.symm.toGroupSchemeHomOver).comp
    ((GroupSchemeHomOver.ofOverHom
        (U.toMessingVectorExtension.kerMap Z.toMessingVectorExtension f hf)).comp
      Z.kerIso.toGroupSchemeHomOver)

/-- A homomorphism of extensions over `A` is a morphism of extensions over the
linear map it induces on the kernels (proved). -/
theorem isMorphismOverLF_kerVectorGroupHomLF {U : VectorExtensionByGroup A K}
    {Z : VectorExtensionByGroup A V} (f : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f]
    (hf : f ≫ Z.proj = U.proj) :
    IsMorphismOverLF (kerVectorGroupHomLF f hf) U Z f := by
  refine ⟨inferInstance, hf, ?_⟩
  rw [kerVectorGroupHomLF, GroupSchemeHomOver.overHom_comp, GroupSchemeHomOver.overHom_comp,
    GroupSchemeHomOver.overHom_ofOverHom, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [U.kerIso.overHom_comp_symm, Category.id_comp]

/-- **Boundary (short five lemma for vector extensions, locally free
category).**

A morphism of extensions of `A` by the *same* locally free vector group `V`
which is the identity on the kernel and on `A` is an isomorphism.  For fppf
sheaves of abelian groups this is the short five lemma; it is proved in round
M-CRYS 6F.  Nothing assumes it. -/
def ExtensionShortFiveLemmaLocallyFree (A : CommGroupSchemeOver S) : Prop :=
  ∀ (V : LocallyFreeVectorGroup S) (Y Z : VectorExtensionByGroup A V)
    (v : Y.E.overObj ⟶ Z.E.overObj), IsMorphismOverLF V.idHom Y Z v → IsIso v

/-- **Representability of the classifying functor by the extension `U`**
(Mazur–Messing I), in the *actual* source category: for every finite **locally
free** vector group `V` over `S`, pushing `U` forward is a bijection

```text
Hom(K, V)  ≃  ExtVecClassLF A V = Ext(A, V).
```

This is the corrected form of round 6C's `ExtVecRepresentation`, which
quantified only over the finite free vector groups `V(O_S^n)`. -/
def ExtVecRepresentationLocallyFree (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {K : LocallyFreeVectorGroup S} (U : VectorExtensionByGroup A K) : Prop :=
  ∀ V : LocallyFreeVectorGroup S,
    Function.Bijective fun φ : LocallyFreeVectorGroupHom K V => extVecMapLF H φ (extClassLF U)

/-- **Representability by pushouts of one fixed extension.**

For a fixed extension `U` of `A` by `K`, this is the exact amount of pushout
geometry needed to say that `U` represents `Ext(A,-)`: for each `K → V` it
supplies the pushout of `U` (not pushouts of arbitrary extensions), and the
resulting map from linear maps to extension classes is bijective.

This is strictly narrower than
`VectorExtensionPushoutRepresentabilityLocallyFree A` together with
`ExtVecRepresentationLocallyFree`: the latter asks for the contracted product
of every extension of `A`, whereas coherent base change for a chosen universal
extension only uses contracted products of that one extension. -/
structure ExtVecRepresentationFromExtension
    {K : LocallyFreeVectorGroup S} (U : VectorExtensionByGroup A K) where
  /-- The chosen pushout of the fixed extension `U` along `φ : K → V`. -/
  pushoutObj : ∀ (V : LocallyFreeVectorGroup S)
    (_φ : LocallyFreeVectorGroupHom K V), VectorExtensionByGroup A V
  /-- The structural morphism from `U` to the chosen pushout. -/
  pushoutHom : ∀ (V : LocallyFreeVectorGroup S)
    (φ : LocallyFreeVectorGroupHom K V),
    U.E.overObj ⟶ (pushoutObj V φ).E.overObj
  /-- The chosen object and morphism have the actual pushout universal property. -/
  isExtensionPushout : ∀ (V : LocallyFreeVectorGroup S)
    (φ : LocallyFreeVectorGroupHom K V),
    IsExtensionPushoutLF φ U (pushoutObj V φ) (pushoutHom V φ)
  /-- Pushouts of `U` classify every vector extension uniquely. -/
  bijective : ∀ V : LocallyFreeVectorGroup S,
    Function.Bijective fun φ : LocallyFreeVectorGroupHom K V =>
      extClassLF (pushoutObj V φ)

namespace ExtVecRepresentationFromExtension

/-- A global pushout operation and the usual representability statement give
the fixed-extension formulation.  The converse is intentionally absent: the
fixed formulation contains no assertion about pushouts of unrelated
extensions. -/
def ofGlobal (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {K : LocallyFreeVectorGroup S} {U : VectorExtensionByGroup A K}
    (hrep : ExtVecRepresentationLocallyFree H U) :
    ExtVecRepresentationFromExtension U where
  pushoutObj V φ := H.pushoutObj φ U
  pushoutHom V φ := H.pushoutHom φ U
  isExtensionPushout V φ := H.isExtensionPushoutLF_pushoutHom φ U
  bijective V := hrep V

end ExtVecRepresentationFromExtension

/-- **The functor `Ext(A, -)` is represented by the locally free vector group
`K`.** -/
def VectorExtensionFunctorRepresentedByLocallyFree
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (K : LocallyFreeVectorGroup S) : Prop :=
  ∃ U : VectorExtensionByGroup A K, ExtVecRepresentationLocallyFree H U

/-- **(A) A universal Messing vector extension represents the classifying
functor** (proved), in the locally free category.

Injectivity uses only the uniqueness half of Messing's universal property;
surjectivity uses the pushout hypothesis and the short five lemma. -/
theorem extVecRepresentationLocallyFree_of_isUniversal
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (hfive : ExtensionShortFiveLemmaLocallyFree A) {K : LocallyFreeVectorGroup S}
    (U : VectorExtensionByGroup A K)
    (hU : IsUniversalMessingVectorExtension U.toMessingVectorExtension) :
    ExtVecRepresentationLocallyFree H U := by
  intro V
  constructor
  · intro φ ψ hpq
    obtain ⟨e, he, hei⟩ := extClassLF_eq_iff.1 hpq
    have hφ := H.isExtensionPushoutLF_pushoutHom φ U
    have hψ := H.isExtensionPushoutLF_pushoutHom ψ U
    have h1 : IsMorphismOverLF φ U (H.pushoutObj ψ U) (H.pushoutHom φ U ≫ e) :=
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
    refine ⟨kerVectorGroupHomLF f hfA, ?_⟩
    obtain ⟨v, ⟨hv, -⟩, -⟩ :=
      (H.isExtensionPushoutLF_pushoutHom (kerVectorGroupHomLF f hfA) U).2 V
        V.idHom Z f
        ((isMorphismOverLF_kerVectorGroupHomLF f hfA).congr_hom
          (GroupSchemeHomOver.comp_id _).symm)
    haveI := hfive V (H.pushoutObj (kerVectorGroupHomLF f hfA) U) Z v hv
    exact extClassLF_eq_iff.2 ⟨v, hv, inferInstance⟩

/-- **Rigidity of an extension in the locally free category** (Mazur–Messing I:
`Hom(E, V) = 0` for the universal extension `E` and any vector group `V`).

*Intermediate hypothesis.*  Round M-CRYS 6F must decide whether this can be
replaced by the much smaller input `Hom(A, V) = 0` together with the short five
lemma and fppf descent; it is carried explicitly until then. -/
def VectorExtensionHomRigidityLocallyFree (X : MessingVectorExtension A) : Prop :=
  ∀ (V : LocallyFreeVectorGroup S) (h : X.E.overObj ⟶ V.toGroup.overObj),
    IsMonHom h → h = 1

/-- **Rigidity implies uniqueness of morphisms of extensions** (proved). -/
theorem hom_unique_of_rigidityLF {K : LocallyFreeVectorGroup S}
    {U : VectorExtensionByGroup A K}
    (hR : VectorExtensionHomRigidityLocallyFree U.toMessingVectorExtension)
    {V : LocallyFreeVectorGroup S} (Z : VectorExtensionByGroup A V)
    {f g : U.E.overObj ⟶ Z.E.overObj} (hf : IsMonHom f) (hg : IsMonHom g)
    (hfA : f ≫ Z.proj = U.proj) (hgA : g ≫ Z.proj = U.proj) : f = g := by
  haveI := hf; haveI := hg
  have hdmon : IsMonHom (f * g⁻¹) := by
    rw [Hom.mul_def, Hom.inv_def]
    infer_instance
  have hdproj : (f * g⁻¹) ≫ Z.proj = 1 := by
    rw [MonObj.mul_comp, Hom.inv_def, Category.assoc, GrpObj.inv_hom,
      ← Category.assoc, hfA, hgA, ← Hom.inv_def, mul_inv_cancel]
  obtain ⟨e, he, -⟩ := Z.toMessingVectorExtension.incl_isKernel (f * g⁻¹) hdproj
  haveI : IsMonHom e := isMonHom_of_comp_incl e (by rw [he]; exact hdmon)
  have h0 : e ≫ Z.kerIso.overHom = 1 := hR V _ inferInstance
  have he0 : e = 1 := by
    have h1 := congrArg (fun t => t ≫ Z.kerIso.symm.overHom) h0
    simp only [Category.assoc, GroupSchemeIsoOver.overHom_comp_symm, Category.comp_id,
      MonObj.one_comp] at h1
    exact h1
  have : f * g⁻¹ = 1 := by rw [← he, he0, MonObj.one_comp]
  exact mul_inv_eq_one.1 this

/-! ## 8. Representability → universality, with **no** global-freeness bridge -/

/-- **(B) A representing extension is a universal Messing vector extension**
(proved), *without* `LocallyFreeVectorGroupsAreFree`.

This is the theorem round M-CRYS 6D exists to repair.  In round 6C the
corresponding statement had to convert the kernel of an arbitrary Messing
extension `Y` into a finite **free** vector group, which required the generally
false proposition `LocallyFreeVectorGroupsAreFree S`.  Here `Y` enters the
classification directly through its own kernel: the pair
`⟨Y.ker, Y.ker_isVectorGroupLocally⟩` is already an object of the source
category, and `Y` together with the identity identification is an object of
`VectorExtensionByGroup A ⟨Y.ker, _⟩`.

*Intermediate theorem.*  It still carries the rigidity hypothesis
`VectorExtensionHomRigidityLocallyFree`, which round M-CRYS 6F must minimise or
remove; the pushout hypothesis is discharged in round M-CRYS 6E. -/
theorem isUniversal_of_extVecRepresentationLocallyFree
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {K : LocallyFreeVectorGroup S} {U : VectorExtensionByGroup A K}
    (hrep : ExtVecRepresentationLocallyFree H U)
    (hR : VectorExtensionHomRigidityLocallyFree U.toMessingVectorExtension) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension := by
  intro Y
  -- the kernel of `Y` is *itself* an object of the source category
  let W : LocallyFreeVectorGroup S := ⟨Y.ker, Y.ker_isVectorGroupLocally⟩
  let Z : VectorExtensionByGroup A W := ⟨Y, GroupSchemeIsoOver.refl _⟩
  obtain ⟨φ, hφ⟩ := (hrep W).2 (extClassLF Z)
  obtain ⟨w, hw, hwi⟩ := extClassLF_eq_iff.1 hφ
  have hu := H.isExtensionPushoutLF_pushoutHom φ U
  have hmor : IsMorphismOverLF φ U Z (H.pushoutHom φ U ≫ w) :=
    (hu.1.comp hw).congr_hom (GroupSchemeHomOver.comp_id φ)
  refine ⟨H.pushoutHom φ U ≫ w, ⟨hmor.isMonHom, hmor.over_A⟩, ?_⟩
  rintro f ⟨hfmon, hfA⟩
  exact hom_unique_of_rigidityLF hR Z hfmon hmor.isMonHom hfA hmor.over_A

/-! ## 9. The corrected remaining classical theorem -/

/-- **The exact classical theorem of Mazur–Messing that remains, in the actual
source category.**

There is a finite **locally free** vector group `K` over `S` and an extension
`U` of `A` by `K` which represents the classifying functor `V ↦ Ext(A, V)` on
the locally free category and is rigid — given that pushouts of vector
extensions exist.

Compared with round 6C's `MazurMessingRepresentabilityTheorem` this quantifies
over the actual objects `IsVectorGroupLocally`, so no global-freeness bridge is
needed to reach Messing's universal property. -/
def MazurMessingRepresentabilityTheoremLocallyFree (A : CommGroupSchemeOver S) : Prop :=
  ∃ (H : VectorExtensionPushoutRepresentabilityLocallyFree A) (K : LocallyFreeVectorGroup S)
    (U : VectorExtensionByGroup A K),
    ExtVecRepresentationLocallyFree H U ∧
      VectorExtensionHomRigidityLocallyFree U.toMessingVectorExtension

/-- **The payoff** (proved): the corrected representability theorem gives the
existence of a universal Messing vector extension of `A`.

Unlike round 6C's `messingUniversalVectorExtensionExists_of_representability`,
this deduction uses **no** `LocallyFreeVectorGroupsAreFree`. -/
theorem messingUniversalVectorExtensionExists_of_representabilityLocallyFree
    (h : MazurMessingRepresentabilityTheoremLocallyFree A) :
    MessingUniversalVectorExtensionExistsStatement A := by
  obtain ⟨H, K, U, hrep, hR⟩ := h
  exact ⟨U.toMessingVectorExtension, isUniversal_of_extVecRepresentationLocallyFree H hrep hR⟩

/-- **Converse** (proved): a universal Messing vector extension whose kernel is
identified with a locally free vector group `K` represents the classifying
functor on the locally free category. -/
theorem vectorExtensionFunctorRepresentedByLocallyFree_of_universal
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (hfive : ExtensionShortFiveLemmaLocallyFree A) {K : LocallyFreeVectorGroup S}
    (U : VectorExtensionByGroup A K)
    (hU : IsUniversalMessingVectorExtension U.toMessingVectorExtension) :
    VectorExtensionFunctorRepresentedByLocallyFree H K :=
  ⟨U, extVecRepresentationLocallyFree_of_isUniversal H hfive U hU⟩

/-- **Every Messing extension defines a class in the locally free
classification** (proved).  This is the statement that round 6C could only
obtain from `LocallyFreeVectorGroupsAreFree`. -/
def MessingVectorExtension.toByGroup (Y : MessingVectorExtension A) :
    VectorExtensionByGroup A ⟨Y.ker, Y.ker_isVectorGroupLocally⟩ :=
  ⟨Y, GroupSchemeIsoOver.refl _⟩

/-! ## 10. The finite free development of round 6C is a specialization

Nothing of round 6C is deleted: the finite free vector groups are objects of
the source category, and the round-6C category embeds into this one.  What is
retracted is only the claim that the finite free classification *is* the final
Mazur–Messing theorem over an arbitrary base. -/

variable {n m k : Type u}

/-- **A finite free vector group `V(O_S^n)` is a locally free vector group.**
(The adapter of §10: the round-6C index category sits inside the actual source
category.) -/
def freeLocallyFreeVectorGroup (n : Type u) [Finite n] (S : Scheme.{u}) :
    LocallyFreeVectorGroup S :=
  ⟨vectorGroupOn n S, (isVectorGroup_affineSpaceGroup n S).isVectorGroupLocally⟩

@[simp] theorem freeLocallyFreeVectorGroup_toGroup (n : Type u) [Finite n] (S : Scheme.{u}) :
    (freeLocallyFreeVectorGroup n S).toGroup = vectorGroupOn n S := rfl

/-- A round-6C extension by `V(O_S^n)` is an extension by the corresponding
locally free vector group. -/
def VectorExtensionBy.toByGroup [Finite n] (X : VectorExtensionBy A n) :
    VectorExtensionByGroup A (freeLocallyFreeVectorGroup n S) :=
  ⟨X.toMessingVectorExtension, X.kerIso⟩

/-- Conversely, an extension by a free vector group is a round-6C extension. -/
def VectorExtensionByGroup.toFinFree [Finite n]
    (X : VectorExtensionByGroup A (freeLocallyFreeVectorGroup n S)) :
    VectorExtensionBy A n :=
  ⟨X.toMessingVectorExtension, X.kerIso⟩

@[simp] theorem VectorExtensionByGroup.toFinFree_toByGroup [Finite n]
    (X : VectorExtensionByGroup A (freeLocallyFreeVectorGroup n S)) :
    X.toFinFree.toByGroup = X := rfl

@[simp] theorem VectorExtensionBy.toByGroup_toFinFree [Finite n] (X : VectorExtensionBy A n) :
    X.toByGroup.toFinFree = X := rfl

/-- **The two notions of morphism agree** on the finite free part (proved by
definitional unfolding): the round-6C morphisms of extensions are exactly the
locally-free morphisms between the corresponding objects. -/
theorem isMorphismOverLF_iff_isMorphismOver [Finite n] [Finite m]
    (φ : VectorGroupHom n m S) (X : VectorExtensionBy A n) (Y : VectorExtensionBy A m)
    (f : X.E.overObj ⟶ Y.E.overObj) :
    IsMorphismOverLF φ X.toByGroup Y.toByGroup f ↔ IsMorphismOver φ X Y f := Iff.rfl

/-- **The two groupoids agree** on the finite free part. -/
theorem isoByLF_iff_isoBy [Finite n] (X Y : VectorExtensionBy A n) :
    IsoByLF X.toByGroup Y.toByGroup ↔ IsoBy X Y := Iff.rfl

/-- The round-6C set of classes maps to the generalized one. -/
def extClassToLF [Finite n] : ExtVecClass A n → ExtVecClassLF A (freeLocallyFreeVectorGroup n S) :=
  Quotient.map VectorExtensionBy.toByGroup fun _ _ h => (isoByLF_iff_isoBy _ _).2 h

/-- ... and back. -/
def extClassOfLF [Finite n] :
    ExtVecClassLF A (freeLocallyFreeVectorGroup n S) → ExtVecClass A n :=
  Quotient.map VectorExtensionByGroup.toFinFree fun _ _ h => (isoByLF_iff_isoBy _ _).1 h

@[simp] theorem extClassOfLF_extClassToLF [Finite n] (c : ExtVecClass A n) :
    extClassOfLF (extClassToLF c) = c :=
  Quotient.inductionOn c fun _ => rfl

@[simp] theorem extClassToLF_extClassOfLF [Finite n]
    (c : ExtVecClassLF A (freeLocallyFreeVectorGroup n S)) :
    extClassToLF (extClassOfLF c) = c :=
  Quotient.inductionOn c fun _ => rfl

/-- **The round-6C classification embeds into (in fact agrees with) the
generalized one**: `Ext(A, V(O_S^n))` computed in the finite free category is
the same set of classes as computed in the locally free category. -/
def extClassEquivLF [Finite n] :
    ExtVecClass A n ≃ ExtVecClassLF A (freeLocallyFreeVectorGroup n S) where
  toFun := extClassToLF
  invFun := extClassOfLF
  left_inv := extClassOfLF_extClassToLF
  right_inv := extClassToLF_extClassOfLF

/-- A linear map of finite free vector groups, read as a morphism of the actual
source category.  (The two types are definitionally equal; the abbreviation
merely pins the locally free objects, which keeps elaboration deterministic.) -/
abbrev freeVectorGroupHomLF [Finite n] [Finite m] (φ : VectorGroupHom n m S) :
    LocallyFreeVectorGroupHom (freeLocallyFreeVectorGroup n S)
      (freeLocallyFreeVectorGroup m S) := φ

/-- **The locally free pushout universal property implies the finite free
one** (proved): the locally free property quantifies over strictly more test
objects. -/
theorem isExtensionPushout_of_LF [Finite n] [Finite m] {φ : VectorGroupHom n m S}
    {X : VectorExtensionByGroup A (freeLocallyFreeVectorGroup n S)}
    {Y : VectorExtensionByGroup A (freeLocallyFreeVectorGroup m S)}
    {u : X.E.overObj ⟶ Y.E.overObj}
    (h : IsExtensionPushoutLF (freeVectorGroupHomLF φ) X Y u) :
    IsExtensionPushout φ X.toFinFree Y.toFinFree u := by
  refine ⟨h.1, ?_⟩
  intro l _ χ Z w hw
  exact h.2 (freeLocallyFreeVectorGroup l S) χ Z.toByGroup w hw

/-- **The locally free pushout boundary implies the finite free one** (proved). -/
theorem VectorExtensionPushoutRepresentabilityLocallyFree.toFinFree
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A) :
    VectorExtensionPushoutRepresentability A := by
  intro n m _ _ φ X
  obtain ⟨Y, u, hu⟩ := H (freeLocallyFreeVectorGroup n S) (freeLocallyFreeVectorGroup m S)
    φ X.toByGroup
  exact ⟨Y.toFinFree, u, isExtensionPushout_of_LF hu⟩

/-- **The locally free short five lemma implies the finite free one** (proved). -/
theorem ExtensionShortFiveLemmaLocallyFree.toFinFree
    (h : ExtensionShortFiveLemmaLocallyFree A) : ExtensionShortFiveLemma A := by
  intro m _ Y Z v hv
  exact h (freeLocallyFreeVectorGroup m S) Y.toByGroup Z.toByGroup v hv

/-- **The locally free rigidity implies the finite free one** (proved). -/
theorem VectorExtensionHomRigidityLocallyFree.toFinFree {X : MessingVectorExtension A}
    (h : VectorExtensionHomRigidityLocallyFree X) : VectorExtensionHomRigidity X := by
  intro m _ f hf
  exact h (freeLocallyFreeVectorGroup m S) f hf

/-- **The classifying functors agree on the finite free part** (proved): the
class equivalence of §10 intertwines the round-6C pushout action with the
generalized one. -/
theorem extClassToLF_extVecMap [Finite n] [Finite m]
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A) (φ : VectorGroupHom n m S)
    (c : ExtVecClass A n) :
    extClassToLF (extVecMap H.toFinFree φ c)
      = extVecMapLF H (freeVectorGroupHomLF φ) (extClassToLF c) := by
  refine Quotient.inductionOn c fun X => ?_
  have h1 : IsExtensionPushout φ X (H.toFinFree.pushoutObj φ X) (H.toFinFree.pushoutHom φ X) :=
    H.toFinFree.isExtensionPushout_pushoutHom φ X
  have h2 : IsExtensionPushout φ X.toByGroup.toFinFree
      (H.pushoutObj (freeVectorGroupHomLF φ) X.toByGroup).toFinFree
      (H.pushoutHom (freeVectorGroupHomLF φ) X.toByGroup) :=
    isExtensionPushout_of_LF
      (H.isExtensionPushoutLF_pushoutHom (freeVectorGroupHomLF φ) X.toByGroup)
  have key : IsoByLF (H.toFinFree.pushoutObj φ X).toByGroup
      (H.pushoutObj (freeVectorGroupHomLF φ) X.toByGroup) :=
    (isoByLF_iff_isoBy (H.toFinFree.pushoutObj φ X)
      (H.pushoutObj (freeVectorGroupHomLF φ) X.toByGroup).toFinFree).2 (h1.unique h2)
  show extClassLF (H.toFinFree.pushoutObj φ X).toByGroup
      = extClassLF (H.pushoutObj (freeVectorGroupHomLF φ) X.toByGroup)
  exact extClassLF_eq_iff.2 key

/-- **The round-6C representability theorem is exactly the specialization of the
corrected one to a free representing kernel** (proved): if `U` represents the
classifying functor on the actual locally free category, then it represents the
round-6C finite free functor as well.

This is the precise sense in which the finite free development of round 6C
remains mathematically valid: it is the restriction of the present one to the
free objects.  The converse fails in general, which is exactly why round 6D
exists. -/
theorem extVecRepresentation_of_locallyFree [Finite k]
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A) (U : VectorExtensionBy A k)
    (hrep : ExtVecRepresentationLocallyFree H U.toByGroup) :
    ExtVecRepresentation H.toFinFree U := by
  intro m _
  have hcompat : ∀ φ : VectorGroupHom k m S,
      extClassToLF (extVecMap H.toFinFree φ (extClass U))
        = extVecMapLF H (freeVectorGroupHomLF φ) (extClassLF U.toByGroup) := fun φ =>
    extClassToLF_extVecMap H φ (extClass U)
  have hbij := hrep (freeLocallyFreeVectorGroup m S)
  constructor
  · intro φ ψ hφψ
    refine hbij.1 ?_
    show extVecMapLF H (freeVectorGroupHomLF φ) (extClassLF U.toByGroup)
        = extVecMapLF H (freeVectorGroupHomLF ψ) (extClassLF U.toByGroup)
    rw [← hcompat φ, ← hcompat ψ]
    exact congrArg extClassToLF hφψ
  · intro c
    obtain ⟨φ, hφ⟩ := hbij.2 (extClassToLF c)
    refine ⟨φ, ?_⟩
    show extVecMap H.toFinFree φ (extClass U) = c
    refine extClassEquivLF.injective ?_
    show extClassToLF (extVecMap H.toFinFree φ (extClass U)) = extClassToLF c
    rw [hcompat φ]
    exact hφ

end Messing
end Dieudonne
end Va3
