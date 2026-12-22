import RequestProject.Crystalline.LieTangentDualNumbers
import RequestProject.Crystalline.VectorGroupPredicate

/-!
# `Lie(G)` at the identity, for an arbitrary (possibly non-affine) group scheme

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: the crystal of the abelian scheme `A`
  is *the dual of the Lie algebra of the universal vector extension `E(A)` of
  `A` (or of its `p`-divisible group)*.  The universal vector extension of a
  positive-dimensional abelian scheme is **not** an affine group scheme, so the
  `Lie` occurring in the source must be defined intrinsically at the identity
  section.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I: `Lie(G)` is the `S`-module of tangent vectors at the identity, i.e.
  the kernel of `G(S[ε]) → G(S)`, with its `S`-module structure coming from the
  dual-number scalings `ε ↦ r ε`.

## What this file does (round M-CRYS 5D, §§3–6)

For an actual commutative group scheme `G` over an actual affine base `Spec R`
it constructs

```text
LieTangent R G  :=  { v : Spec R[ε] ⟶ G over Spec R  |  v ∘ (ε ↦ 0) = e,
                                                        v infinitesimally additive }
```

as an actual `R`-module:

* the elements are **actual scheme morphisms over `Spec R`**, i.e. morphisms
  `dPt R ⟶ G.overObj` of `Over (Spec R)`, not points of a detached functor;
* the addition is the **actual group law of `G`** (through Mathlib's group
  structure on the hom-sets of a group object of a cartesian monoidal
  category), so `AddCommGroup` is inherited from the group axioms of `G`;
* the scalar action of `r : R` is precomposition with the actual dual-number
  scaling `ε ↦ r ε`;
* **no affineness hypothesis appears**, and the global sections `Γ(G, O_G)`
  are never used.  In particular the definition applies verbatim to a
  non-affine abelian scheme and to the total space of its universal vector
  extension.

### The infinitesimal-additivity condition

The one module axiom that does *not* follow formally from the group axioms is
`(r + s) • v = r • v + s • v`.  Geometrically it is the statement

```text
v ∘ (ε ↦ ε₁ + ε₂)  =  (v ∘ (ε ↦ ε₁)) · (v ∘ (ε ↦ ε₂))     in G(R[ε₁, ε₂]),
```

`Va3.Lie.IsInfinitesimallyAdditive` below.  For every tangent vector of a group
scheme this is a *theorem*, but its proof in this generality identifies
`Spec R[ε₁, ε₂]` with the pushout `Spec R[ε₁] ⊔_{Spec R} Spec R[ε₂]` (gluing of
schemes along a closed subscheme), which the pinned Mathlib does not have.  It
is therefore imposed as a condition on the elements of `LieTangent R G`, where

* it is preserved by the group law, by inversion and by all the scalings, so
  `LieTangent R G` is an actual `R`-module (`§4`, `§5` of the round);
* it is preserved by all homomorphisms of group schemes, so `Lie` is an actual
  functor (`§6`);
* it is *proved* for every tangent vector of the vector groups in
  `RequestProject/Crystalline/LieTangentVectorGroup.lean` (the non-vacuity
  test), where it is verified by an actual computation with dual numbers.

## Main declarations

* `Va3.Lie.IsTangentVector`, `Va3.Lie.IsInfinitesimallyAdditive` — the two
  conditions.
* `Va3.Lie.lieTangentSubgroup` — the subgroup of `Hom_{Spec R}(Spec R[ε], G)`
  they cut out; the group law is the group law of `G`.
* `Va3.Lie.LieTangent` — `Lie(G)`, with `AddCommGroup` and `Module R`
  instances.
* `Va3.Lie.lieTangentMap` — functoriality, an actual `R`-linear map
  `Lie(G) →ₗ[R] Lie(H)`, with `lieTangentMap_id`, `lieTangentMap_comp` and
  invariance under isomorphism `lieTangentCongr`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Lie

variable {R : CommRingCat.{u}} {G H K : CommGroupSchemeOver (Spec R)}

/-! ## 1. The two conditions -/

/-- **A tangent vector at the identity**: an `R[ε]`-point of `G` whose
reduction along `ε ↦ 0` is the identity section.

`v` is an actual morphism `Spec R[ε] ⟶ G` of schemes over `Spec R`, and the
condition is the actual equality `v ∘ (ε ↦ 0) = e` of morphisms
`Spec R ⟶ G` (the unit `1` of the hom-group of the group object `G` is the
identity section).  No affineness is required of `G`. -/
def IsTangentVector (v : dPt R ⟶ G.overObj) : Prop := zeroSec R ≫ v = 1

/-- **Infinitesimal additivity of a tangent vector**:

```text
v(ε₁ + ε₂) = v(ε₁) · v(ε₂)   in   G(R[ε₁, ε₂]).
```

This says that the group law of `G` adds tangent vectors, which is what makes
the scalar action of `R` additive in the scalar.  It is a theorem for every
tangent vector of a group scheme; its general proof needs the pushout
`Spec R[ε₁, ε₂] = Spec R[ε₁] ⊔_{Spec R} Spec R[ε₂]`, unavailable in the pinned
Mathlib, so it is carried as a condition here (and proved for vector groups in
`RequestProject/Crystalline/LieTangentVectorGroup.lean`). -/
def IsInfinitesimallyAdditive (v : dPt R ⟶ G.overObj) : Prop :=
  tDiag R ≫ v = (tInjLeft R ≫ v) * (tInjRight R ≫ v)

/-! ## 2. The Lie algebra as an actual subgroup of an actual hom-group -/

/-- **`Lie(G)` as a subgroup of `G(R[ε])`.**

The hom-set `Hom_{Over (Spec R)}(Spec R[ε], G)` is a commutative group because
`G` is a commutative group object of `Over (Spec R)` (the group law is the
actual multiplication of `G`), and the two conditions of §1 cut out a subgroup:
this is §4 of the round instructions — zero, associativity, commutativity and
inverses all come from the actual group law of `G`. -/
def lieTangentSubgroup (R : CommRingCat.{u}) (G : CommGroupSchemeOver (Spec R)) :
    Subgroup (dPt R ⟶ G.overObj) where
  carrier := {v | IsTangentVector v ∧ IsInfinitesimallyAdditive v}
  one_mem' := by
    refine ⟨MonObj.comp_one _, ?_⟩
    show tDiag R ≫ (1 : dPt R ⟶ G.overObj) = _
    rw [MonObj.comp_one, MonObj.comp_one, MonObj.comp_one, one_mul]
  mul_mem' := by
    rintro v w ⟨hv1, hv2⟩ ⟨hw1, hw2⟩
    refine ⟨?_, ?_⟩
    · show zeroSec R ≫ (v * w) = 1
      rw [MonObj.comp_mul, hv1, hw1, one_mul]
    · show tDiag R ≫ (v * w) = _
      rw [MonObj.comp_mul, hv2, hw2, MonObj.comp_mul, MonObj.comp_mul,
        mul_mul_mul_comm]
  inv_mem' := by
    rintro v ⟨hv1, hv2⟩
    refine ⟨?_, ?_⟩
    · show zeroSec R ≫ v⁻¹ = 1
      rw [GrpObj.comp_inv, hv1, inv_one]
    · show tDiag R ≫ v⁻¹ = _
      rw [GrpObj.comp_inv, hv2, GrpObj.comp_inv, GrpObj.comp_inv, mul_inv]

/-- **The Lie algebra of a commutative group scheme over an affine base**, at
the identity section, with no affineness hypothesis: the `R`-module of tangent
vectors (Messing, LNM 264, Ch. I; Vasiu §5.2.2). -/
def LieTangent (R : CommRingCat.{u}) (G : CommGroupSchemeOver (Spec R)) : Type u :=
  Additive (lieTangentSubgroup R G)

namespace LieTangent

instance instAddCommGroup : AddCommGroup (LieTangent R G) :=
  inferInstanceAs (AddCommGroup (Additive (lieTangentSubgroup R G)))

/-- The underlying morphism `Spec R[ε] ⟶ G` of a tangent vector. -/
def hom (v : LieTangent R G) : dPt R ⟶ G.overObj :=
  ((Additive.toMul v : lieTangentSubgroup R G) : dPt R ⟶ G.overObj)

/-- Every element of `Lie(G)` reduces to the identity section along `ε ↦ 0`. -/
theorem isTangentVector (v : LieTangent R G) : IsTangentVector v.hom :=
  (Additive.toMul v).2.1

/-- Every element of `Lie(G)` is infinitesimally additive. -/
theorem isInfinitesimallyAdditive (v : LieTangent R G) :
    IsInfinitesimallyAdditive v.hom :=
  (Additive.toMul v).2.2

/-! ### Affine localization at the identity over a local base -/

/-- Over the spectrum of a local ring, one affine open neighbourhood of the
closed-point value of the identity section contains the entire identity
section.  Indeed, its inverse image is an open of the local spectrum containing
the closed point, hence is the whole spectrum. -/
theorem exists_affineOpen_identitySection [IsLocalRing R] :
    ∃ U : G.carrier.Opens,
      IsAffineOpen U ∧ G.one ⁻¹ᵁ U = ⊤ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    G.carrier.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (G.one (IsLocalRing.closedPoint R))) isOpen_univ
  exact ⟨U, hU, Scheme.preimage_eq_top_of_closedPoint_mem G.one hxU⟩

/-- If an open of a group scheme contains its identity section over a local
base, then it contains the whole image of every dual-number tangent vector.
The reduction `Spec R → Spec R[ε]` is a homeomorphism, so a tangent vector
cannot acquire a new topological image away from the identity on the
nilpotent thickening. -/
theorem preimage_eq_top_of_isTangentVector
    [IsLocalRing R] {w : dPt R ⟶ G.overObj} (hw : IsTangentVector w)
    (U : G.carrier.Opens) (hU : G.one ⁻¹ᵁ U = ⊤) :
    w.left ⁻¹ᵁ U = ⊤ := by
  rw [eq_top_iff]
  intro x _hx
  obtain ⟨y, rfl⟩ := (zeroSec_isHomeomorph R).surjective x
  have hv : (zeroSec R).left ≫ w.left = G.one :=
    congrArg CommaMorphism.left hw
  change w.left ((zeroSec R).left y) ∈ U
  rw [← Scheme.Hom.comp_apply, hv]
  exact hU.ge trivial

/-- Intrinsic tangent vectors are the bundled specialization of
`preimage_eq_top_of_isTangentVector`. -/
theorem preimage_eq_top_of_identitySection
    [IsLocalRing R] (v : LieTangent R G) (U : G.carrier.Opens)
    (hU : G.one ⁻¹ᵁ U = ⊤) : v.hom.left ⁻¹ᵁ U = ⊤ :=
  preimage_eq_top_of_isTangentVector v.isTangentVector U hU

/-- Every intrinsic tangent vector over a local affine base factors through a
single affine open neighbourhood of the identity section.  This is the
source-faithful reduction of tangent finiteness for a non-affine abelian scheme
to an affine calculation at its identity. -/
theorem exists_affineOpen_factorization [IsLocalRing R]
    (v : LieTangent R G) :
    ∃ (U : G.carrier.Opens) (_ : IsAffineOpen U) (w : (dPt R).left ⟶ U),
      w ≫ U.ι = v.hom.left := by
  obtain ⟨U, hUaff, hUone⟩ := exists_affineOpen_identitySection (R := R) (G := G)
  have hUv := preimage_eq_top_of_identitySection v U hUone
  let w : (dPt R).left ⟶ U := IsOpenImmersion.lift U.ι v.hom.left <| by
    simpa [Set.range_subset_iff] using! fun x hx ↦ hUv.ge hx
  exact ⟨U, hUaff, w, IsOpenImmersion.lift_fac U.ι v.hom.left _⟩

/-- A morphism satisfying the two conditions, as an element of `Lie(G)`. -/
def mk (v : dPt R ⟶ G.overObj) (h1 : IsTangentVector v)
    (h2 : IsInfinitesimallyAdditive v) : LieTangent R G :=
  Additive.ofMul (⟨v, h1, h2⟩ : lieTangentSubgroup R G)

@[simp] lemma hom_mk (v : dPt R ⟶ G.overObj) (h1 : IsTangentVector v)
    (h2 : IsInfinitesimallyAdditive v) : (mk v h1 h2).hom = v := rfl

@[ext] theorem ext {v w : LieTangent R G} (h : v.hom = w.hom) : v = w := by
  apply Additive.toMul.injective
  exact Subtype.ext h

@[simp] lemma hom_zero : (0 : LieTangent R G).hom = 1 := rfl

@[simp] lemma hom_add (v w : LieTangent R G) : (v + w).hom = v.hom * w.hom := rfl

@[simp] lemma hom_neg (v : LieTangent R G) : (-v).hom = v.hom⁻¹ := rfl

/-! ## 3. The `R`-module structure

The scalar `r : R` acts by precomposition with the actual dual-number scaling
`ε ↦ r ε` (§5 of the round instructions). -/

lemma isTangentVector_tScale {v : dPt R ⟶ G.overObj} (h : IsTangentVector v) (r : R) :
    IsTangentVector (tScale R r ≫ v) := by
  show zeroSec R ≫ tScale R r ≫ v = 1
  rw [← Category.assoc, zeroSec_tScale]
  exact h

lemma isInfinitesimallyAdditive_tScale {v : dPt R ⟶ G.overObj}
    (h : IsInfinitesimallyAdditive v) (r : R) :
    IsInfinitesimallyAdditive (tScale R r ≫ v) := by
  show tDiag R ≫ tScale R r ≫ v = _
  rw [← Category.assoc, ← tScale_tDiag, Category.assoc, h, MonObj.comp_mul,
    ← Category.assoc, ← Category.assoc, tScale_tInjLeft, tScale_tInjRight,
    Category.assoc, Category.assoc]

instance instSMul : SMul R (LieTangent R G) :=
  ⟨fun r v => mk (tScale R r ≫ v.hom) (isTangentVector_tScale v.isTangentVector r)
    (isInfinitesimallyAdditive_tScale v.isInfinitesimallyAdditive r)⟩

@[simp] lemma hom_smul (r : R) (v : LieTangent R G) :
    (r • v).hom = tScale R r ≫ v.hom := rfl

instance instMulAction : MulAction R (LieTangent R G) where
  one_smul v := by ext; simp
  mul_smul r s v := by
    ext
    simp only [hom_smul, ← Category.assoc, tScale_tScale]

instance instDistribMulAction : DistribMulAction R (LieTangent R G) where
  smul_zero r := by ext; simp [MonObj.comp_one]
  smul_add r v w := by ext; simp [MonObj.comp_mul]

/-- **`Lie(G)` is an actual `R`-module** (§5 of the round instructions).

`1 • v = v`, `(r s) • v = r • (s • v)` and `r • (v + w) = r • v + r • w` come
from the composition identities of the dual-number scalings and from the group
law of `G`; `0 • v = 0` holds because `ε ↦ 0 · ε` factors through the base; and
`(r + s) • v = r • v + s • v` is exactly the infinitesimal additivity carried
by the elements of `Lie(G)`, applied to the factorisation
`ε ↦ (r + s) ε  =  (ε ↦ ε₁ + ε₂) ∘ (ε₁ ↦ r ε, ε₂ ↦ s ε)`. -/
instance instModule : Module R (LieTangent R G) where
  add_smul r s v := by
    refine ext ?_
    show tScale R (r + s) ≫ v.hom = (tScale R r ≫ v.hom) * (tScale R s ≫ v.hom)
    rw [← tComb_tDiag R r s, Category.assoc, v.isInfinitesimallyAdditive,
      MonObj.comp_mul, ← Category.assoc, ← Category.assoc, tComb_tInjLeft,
      tComb_tInjRight]
  zero_smul v := by
    refine ext ?_
    show tScale R 0 ≫ v.hom = 1
    rw [tScale_zero, Category.assoc, v.isTangentVector, MonObj.comp_one]

end LieTangent

/-! ## 4. Functoriality (§6 of the round instructions) -/

section Functoriality

variable (f : G.overObj ⟶ H.overObj) [IsMonHom f]

lemma isTangentVector_comp {v : dPt R ⟶ G.overObj} (h : IsTangentVector v) :
    IsTangentVector (v ≫ f) := by
  show zeroSec R ≫ v ≫ f = 1
  rw [← Category.assoc, h, MonObj.one_comp]

lemma isInfinitesimallyAdditive_comp {v : dPt R ⟶ G.overObj}
    (h : IsInfinitesimallyAdditive v) : IsInfinitesimallyAdditive (v ≫ f) := by
  show tDiag R ≫ v ≫ f = _
  rw [← Category.assoc, h, MonObj.mul_comp, Category.assoc, Category.assoc]

/-- **`Lie` is a functor**: an actual homomorphism `f : G ⟶ H` of group schemes
over `Spec R` induces an actual `R`-linear map `Lie(G) →ₗ[R] Lie(H)`, namely
postcomposition of tangent vectors with `f`.  No affineness hypothesis. -/
def lieTangentMap : LieTangent R G →ₗ[R] LieTangent R H where
  toFun v := LieTangent.mk (v.hom ≫ f) (isTangentVector_comp f v.isTangentVector)
    (isInfinitesimallyAdditive_comp f v.isInfinitesimallyAdditive)
  map_add' v w := by
    refine LieTangent.ext ?_
    show (v.hom * w.hom) ≫ f = (v.hom ≫ f) * (w.hom ≫ f)
    rw [MonObj.mul_comp]
  map_smul' r v := by
    refine LieTangent.ext ?_
    show (tScale R r ≫ v.hom) ≫ f = tScale R r ≫ (v.hom ≫ f)
    rw [Category.assoc]

@[simp] lemma lieTangentMap_hom (v : LieTangent R G) :
    (lieTangentMap f v).hom = v.hom ≫ f := rfl

/-- `Lie` preserves monomorphisms: postcomposition with a monomorphism is
injective on intrinsic dual-number tangent vectors. -/
theorem lieTangentMap_injective_of_mono (f : G.overObj ⟶ H.overObj)
    [IsMonHom f] [Mono f] : Function.Injective (lieTangentMap f) := by
  intro v w hvw
  apply LieTangent.ext
  apply (cancel_mono f).mp
  simpa only [lieTangentMap_hom] using!
    congrArg LieTangent.hom hvw

/-- The trivial morphism between two group schemes over the same base is a
homomorphism of group objects. -/
instance isMonHom_one_over : IsMonHom (1 : G.overObj ⟶ H.overObj) :=
  inferInstanceAs (IsMonHom (toUnit _ ≫ η[H.overObj]))

/-- The differential of the trivial homomorphism is the zero linear map. -/
@[simp] theorem lieTangentMap_one :
    lieTangentMap (1 : G.overObj ⟶ H.overObj) = 0 := by
  refine LinearMap.ext fun v ↦ LieTangent.ext ?_
  show v.hom ≫ (1 : G.overObj ⟶ H.overObj) = 1
  exact MonObj.comp_one v.hom

end Functoriality

/-- **`Lie(id) = id`.** -/
@[simp] theorem lieTangentMap_id :
    lieTangentMap (𝟙 G.overObj) = LinearMap.id (R := R) (M := LieTangent R G) := by
  refine LinearMap.ext fun v => LieTangent.ext ?_
  show v.hom ≫ 𝟙 G.overObj = v.hom
  rw [Category.comp_id]

/-- **`Lie(g ∘ f) = Lie(g) ∘ Lie(f)`.** -/
theorem lieTangentMap_comp (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (g : H.overObj ⟶ K.overObj) [IsMonHom g] :
    lieTangentMap (f ≫ g) = (lieTangentMap g).comp (lieTangentMap f) := by
  refine LinearMap.ext fun v => LieTangent.ext ?_
  show v.hom ≫ f ≫ g = (v.hom ≫ f) ≫ g
  rw [Category.assoc]

/-- **Invariance of `Lie` under an isomorphism of group schemes** (§6): an
isomorphism of group schemes over `Spec R` induces an `R`-linear isomorphism of
Lie algebras. -/
def lieTangentCongr (e : GroupSchemeIsoOver G H) :
    LieTangent R G ≃ₗ[R] LieTangent R H := by
  have h1 : e.overHom ≫ e.symm.overHom = 𝟙 G.overObj := by
    apply Over.OverMorphism.ext
    show e.toHom ≫ inv e.toHom = 𝟙 G.carrier
    simp
  have h2 : e.symm.overHom ≫ e.overHom = 𝟙 H.overObj := by
    apply Over.OverMorphism.ext
    show inv e.toHom ≫ e.toHom = 𝟙 H.carrier
    simp
  refine LinearEquiv.ofLinear (lieTangentMap e.overHom) (lieTangentMap e.symm.overHom)
    ?_ ?_
  · refine LinearMap.ext fun v => LieTangent.ext ?_
    show (v.hom ≫ e.symm.overHom) ≫ e.overHom = v.hom
    rw [Category.assoc, h2, Category.comp_id]
  · refine LinearMap.ext fun v => LieTangent.ext ?_
    show (v.hom ≫ e.overHom) ≫ e.symm.overHom = v.hom
    rw [Category.assoc, h1, Category.comp_id]

@[simp] lemma lieTangentCongr_apply (e : GroupSchemeIsoOver G H) (v : LieTangent R G) :
    (lieTangentCongr e v).hom = v.hom ≫ e.overHom := rfl

end Lie
end Va3
