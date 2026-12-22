import RequestProject.Crystalline.LieTangent
import RequestProject.Crystalline.LieGroupScheme

/-!
# Comparison of the intrinsic tangent Lie algebra with the affine `I/I²` one

Informal source references.

* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I: for an affine group scheme `G = Spec A` over `S = Spec R` with identity
  section `e : A → R` and augmentation ideal `I = ker e`,

  ```text
  Lie(G) = Hom_R(I/I², R) = { R-algebra maps A → R[ε] lifting e }.
  ```

  The right-hand description is the tangent-vector definition used in
  `RequestProject/Crystalline/LieTangent.lean`, the left-hand one is the
  coordinate-ring definition of
  `RequestProject/Crystalline/LieGroupScheme.lean`.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2 — the source uses `Lie` of a
  *non-affine* group, hence the intrinsic definition; this file records how the
  two definitions are related where both make sense.

## What this file does (round M-CRYS 5D, §8)

It constructs the **comparison map from the intrinsic side to the
coordinate-ring side**, for an arbitrary commutative group scheme over
`Spec R` — no affineness is needed to build it:

```text
Va3.Lie.lieTangentToCoordinateRing :
  LieTangent R G  →  AffineCoords.lieOfCoordinateRing R G
```

A tangent vector `v : Spec R[ε] ⟶ G` pulls global sections back to `R[ε]`; the
`ε`-component of that pullback is an `R`-linear map `Γ(G, O_G) → R` which kills
`I²` (because the constant term of `v^*(a)` is `e^*(a)`), so by the universal
property `Va3.Lie.AugmentedAlgebra.omegaLift` it factors through `ω(G) = I/I²`
and gives an element of `Lie(G) = ω(G)^∨`.

What is **proved** here:

* `Va3.Lie.tangentPullback_algebraMap` — the pullback is a map of `R`-algebras
  into `R[ε]`;
* `Va3.Lie.fst_tangentPullback` — its constant term is the augmentation, i.e.
  the tangent vector lifts the identity section;
* `Va3.Lie.lieTangentToCoordinateRing` — the comparison map itself;
* `Va3.Lie.lieTangentToCoordinateRing_smul`,
  `Va3.Lie.lieTangentToCoordinateRing_zero` — it is homogeneous and sends `0`
  to `0`;
* `Va3.Lie.affineTangentOver` — the affine scheme point constructed from a
  functional on `I/I²`, proved to lie over the base and reduce to the unit;
* `Va3.Lie.lieTangentToCoordinateRing_affineTangent` — this construction is a
  right inverse once its sole remaining group-law condition, infinitesimal
  additivity, is supplied.

The main affine result is:

* `Va3.Lie.lieTangentAffineComparison` — for affine `G`, the comparison map is
  an isomorphism of `R`-modules.

  Its group-law content is proved through the elementary two-axis universal
  property of `R[ε₁,ε₂]`: the two projections to `R[ε]` jointly detect maps,
  which proves both infinitesimal additivity and additivity of the comparison.
-/

universe u

open CategoryTheory AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Lie

variable {R : CommRingCat.{u}} {G : CommGroupSchemeOver (Spec R)}

/-! ## 1. Pulling global sections back along a tangent vector -/

/-- **The pullback of global sections along a dual-number point.**

For `v : Spec R[ε] ⟶ G` over `Spec R` this is the ring map
`Γ(G, O_G) ⟶ R[ε]`, `a ↦ v^*(a)`.  No affineness is required to form it; for
affine `G` it is the algebra map that classifies `v`. -/
def tangentPullback (v : dPt R ⟶ G.overObj) : Γ(G.carrier, ⊤) ⟶ dnum R :=
  v.left.appTop ≫ (Scheme.ΓSpecIso (dnum R)).hom

/-- Pullback of global sections along a two-direction dual-number point. -/
def tangentPullback2 (v : dPt2 R ⟶ G.overObj) : Γ(G.carrier, ⊤) ⟶ dnum2 R :=
  v.left.appTop ≫ (Scheme.ΓSpecIso (dnum2 R)).hom

/-- Restricting a two-direction point along `ε₁ ↦ rε`, `ε₂ ↦ sε`
postcomposes its global-section pullback with the corresponding dual-number
ring map. -/
theorem tangentPullback_tComb (v : dPt2 R ⟶ G.overObj) (r s : R) :
    tangentPullback (tComb R r s ≫ v) =
      tangentPullback2 v ≫ dmap21 R (lComb R r s) := by
  show (tComb R r s ≫ v).left.appTop ≫
      (Scheme.ΓSpecIso (dnum R)).hom = _
  rw [Over.comp_left, Scheme.Hom.comp_appTop, tComb_left,
    Category.assoc,
    Scheme.ΓSpecIso_naturality (dmap21 R (lComb R r s)),
    tangentPullback2, Category.assoc]

/-- **The pullback is a map of `R`-algebras into the dual numbers**: it sends
the image of `r : R` under the structure morphism of `G` to `inl r`.  This is
the statement `v^* ∘ (structure map) = (R ↪ R[ε])`. -/
lemma tangentPullback_algebraMap (v : dPt R ⟶ G.overObj) :
    ((Scheme.ΓSpecIso R).inv ≫ G.hom.appTop) ≫ tangentPullback v = dInl R := by
  rw [tangentPullback, Category.assoc, ← Category.assoc (G.hom.appTop),
    ← Scheme.Hom.comp_appTop]
  have hw : v.left ≫ G.hom = Spec.map (dInl R) := Over.w v
  rw [hw, Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]

/-- **The constant term of the pullback is the augmentation.**

If `v` reduces to the identity section along `ε ↦ 0`, then the composite
`Γ(G, O_G) → R[ε] → R` is restriction along the identity section, i.e. the
augmentation of the coordinate ring. -/
lemma tangentPullback_dFst {v : dPt R ⟶ G.overObj} (hv : IsTangentVector v) :
    tangentPullback v ≫ dFst R = G.one.appTop ≫ (Scheme.ΓSpecIso R).hom := by
  have hleft : Spec.map (dFst R) ≫ v.left = G.one := by
    have := congrArg Over.Hom.left hv
    show Spec.map (dFst R) ≫ v.left = _
    simpa using! this
  rw [tangentPullback, Category.assoc, ← Scheme.ΓSpecIso_naturality,
    ← Category.assoc, ← Scheme.Hom.comp_appTop, hleft]

/-! ## 2. The derivation attached to a tangent vector -/

variable (v : LieTangent R G)

/-- The `ε`-component of the pullback of global sections along a tangent
vector: an actual `R`-linear map `Γ(G, O_G) → R`.

`R`-linearity is exactly `tangentPullback_algebraMap`: scalars are pulled back
to `inl`, and `snd (inl r * x) = r * snd x`. -/
def affineDerivation : (AffineCoords.coordAug R G).carrier →ₗ[R] R where
  toFun a := TrivSqZeroExt.snd (tangentPullback v.hom a)
  map_add' a b := by
    show TrivSqZeroExt.snd (tangentPullback v.hom (a + b)) = _
    rw [RingHom.map_add]
    exact TrivSqZeroExt.snd_add _ _
  map_smul' r a := by
    show TrivSqZeroExt.snd (tangentPullback v.hom (r • a)) = _
    rw [Algebra.smul_def, RingHom.map_mul]
    have hr : tangentPullback v.hom (algebraMap R (AffineCoords.coordAug R G).carrier r)
        = TrivSqZeroExt.inl r := by
      have := congrArg (fun m : R ⟶ dnum R => m.hom r) (tangentPullback_algebraMap v.hom)
      have hSimpa := this
      simp [AffineCoords.coordAug, AffineCoords.coordAlgebra,
        RingHom.algebraMap_toAlgebra] at hSimpa ⊢
      exact hSimpa
    rw [hr]
    simp [TrivSqZeroExt.snd_mul]

@[simp] lemma affineDerivation_apply (a : (AffineCoords.coordAug R G).carrier) :
    affineDerivation v a = TrivSqZeroExt.snd (tangentPullback v.hom a) := rfl

/-- The constant term of `v^*(a)` is the value of the augmentation at `a`. -/
lemma fst_tangentPullback (a : (AffineCoords.coordAug R G).carrier) :
    TrivSqZeroExt.fst (tangentPullback v.hom a) = (AffineCoords.coordAug R G).aug a := by
  have := congrArg (fun m : Γ(G.carrier, ⊤) ⟶ R => m.hom a)
    (tangentPullback_dFst v.isTangentVector)
  simpa [dFst, AffineCoords.coordAug] using! this

/-- **The derivation kills `I²`.**  If `a` and `b` both vanish at the identity
section then `v^*(a b)` has zero `ε`-component, because
`snd (x y) = fst x · snd y + fst y · snd x`. -/
lemma affineDerivation_mul_eq_zero (a : (AffineCoords.coordAug R G).carrier)
    (ha : a ∈ (AffineCoords.coordAug R G).augIdeal)
    (b : (AffineCoords.coordAug R G).carrier)
    (hb : b ∈ (AffineCoords.coordAug R G).augIdeal) :
    affineDerivation v (a * b) = 0 := by
  have ha' : TrivSqZeroExt.fst (tangentPullback v.hom a) = 0 := by
    rw [fst_tangentPullback]; exact ha
  have hb' : TrivSqZeroExt.fst (tangentPullback v.hom b) = 0 := by
    rw [fst_tangentPullback]; exact hb
  show TrivSqZeroExt.snd (tangentPullback v.hom (a * b)) = 0
  rw [RingHom.map_mul]
  simp [TrivSqZeroExt.snd_mul, ha', hb']

/-! ## 3. The comparison map -/

/-- **The comparison map from the intrinsic tangent Lie algebra to the
coordinate-ring Lie algebra** (§8 of round M-CRYS 5D).

A tangent vector `v` gives the `R`-linear map `a ↦ ε-part of v^*(a)` on global
sections, which kills `I²` and therefore factors through `ω(G) = I/I²`; the
resulting element of `ω(G)^∨` is the coordinate-ring Lie algebra element
attached to `v`.

No affineness hypothesis is required to define it.  For affine `G` it is
expected to be an isomorphism, which is the content of
`LieTangentAffineComparisonStatement`. -/
def lieTangentToCoordinateRing : AffineCoords.lieOfCoordinateRing R G :=
  AugmentedAlgebra.omegaLift (AffineCoords.coordAug R G) R (affineDerivation v)
    (affineDerivation_mul_eq_zero v)

@[simp] lemma lieTangentToCoordinateRing_toCotangent
    (x : (AffineCoords.coordAug R G).augIdeal) :
    lieTangentToCoordinateRing v ((AffineCoords.coordAug R G).augIdeal.toCotangent x)
      = TrivSqZeroExt.snd (tangentPullback v.hom x.1) := rfl

/-- The infinitesimal component of a tangent pullback on an arbitrary
coordinate is recovered by evaluating the comparison functional on the
universal augmented derivation. -/
theorem snd_tangentPullback_eq_comparison_universalDerivation
    (a : (AffineCoords.coordAug R G).carrier) :
    TrivSqZeroExt.snd (tangentPullback v.hom a) =
      lieTangentToCoordinateRing v
        ((AffineCoords.coordAug R G).universalAugDerivation a) := by
  rw [AugmentedAlgebra.universalAugDerivation_apply,
    lieTangentToCoordinateRing_toCotangent]
  change TrivSqZeroExt.snd (tangentPullback v.hom a) =
    TrivSqZeroExt.snd
      (tangentPullback v.hom
        (a - algebraMap R (AffineCoords.coordAug R G).carrier
          ((AffineCoords.coordAug R G).aug a)))
  rw [map_sub]
  have hscalar : tangentPullback v.hom
      (algebraMap R (AffineCoords.coordAug R G).carrier
        ((AffineCoords.coordAug R G).aug a)) =
      TrivSqZeroExt.inl ((AffineCoords.coordAug R G).aug a) := by
    have h := congrArg
      (fun m : R ⟶ dnum R =>
        m.hom ((AffineCoords.coordAug R G).aug a))
      (tangentPullback_algebraMap v.hom)
    have hSimpa := h
    simp [AffineCoords.coordAug, AffineCoords.coordAlgebra,
      RingHom.algebraMap_toAlgebra] at hSimpa ⊢
    exact hSimpa
  rw [hscalar]
  simp

/-- The comparison map sends `0` to `0`: the constant tangent vector has zero
derivation. -/
@[simp] lemma lieTangentToCoordinateRing_zero :
    lieTangentToCoordinateRing (0 : LieTangent R G) = 0 := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨x, rfl⟩ := (AffineCoords.coordAug R G).augIdeal.toCotangent_surjective m
  rw [lieTangentToCoordinateRing_toCotangent]
  have h0 : tangentPullback (0 : LieTangent R G).hom
      = G.one.appTop ≫ (Scheme.ΓSpecIso R).hom ≫ dInl R := by
    show ((1 : dPt R ⟶ G.overObj)).left.appTop ≫ (Scheme.ΓSpecIso (dnum R)).hom = _
    have h1 : ((1 : dPt R ⟶ G.overObj)).left = Spec.map (dInl R) ≫ G.one := rfl
    rw [h1, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  show TrivSqZeroExt.snd (tangentPullback (0 : LieTangent R G).hom x.1) = 0
  rw [h0]
  simp [dInl]

/-- **The comparison map is homogeneous.**  The scalar action on the intrinsic
side is precomposition with `ε ↦ r ε`, which multiplies the `ε`-component of
the pullback by `r`. -/
@[simp] lemma lieTangentToCoordinateRing_smul (r : R) :
    lieTangentToCoordinateRing (r • v) = r • lieTangentToCoordinateRing v := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨x, rfl⟩ := (AffineCoords.coordAug R G).augIdeal.toCotangent_surjective m
  show TrivSqZeroExt.snd (tangentPullback (r • v).hom x.1)
      = r • TrivSqZeroExt.snd (tangentPullback v.hom x.1)
  have h : tangentPullback (r • v).hom = tangentPullback v.hom ≫ dmap11 R (lScale R r) := by
    show (tScale R r ≫ v.hom).left.appTop ≫ (Scheme.ΓSpecIso (dnum R)).hom = _
    rw [Over.comp_left, tScale_left, Scheme.Hom.comp_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality, tangentPullback, Category.assoc]
  rw [show tangentPullback (r • v).hom x.1
      = dmap11 R (lScale R r) (tangentPullback v.hom x.1) from by
    rw [h]; rfl]
  simp [dmap11, lScale]

/-- Two intrinsic tangent vectors with the same coordinate-ring functional
have identical pullbacks on global sections.  The constant components agree
because both vectors are based at the identity; the infinitesimal components
agree by the universal augmented derivation. -/
theorem tangentPullback_eq_of_lieTangentToCoordinateRing_eq
    {v w : LieTangent R G}
    (h : lieTangentToCoordinateRing v = lieTangentToCoordinateRing w) :
    tangentPullback v.hom = tangentPullback w.hom := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply TrivSqZeroExt.ext
  · rw [fst_tangentPullback, fst_tangentPullback]
  · rw [snd_tangentPullback_eq_comparison_universalDerivation,
      snd_tangentPullback_eq_comparison_universalDerivation, h]

/-- **Injectivity of the affine intrinsic/coordinate comparison.**

For affine `G`, global-section pullback determines a dual-number morphism.
Together with the preceding constant/infinitesimal component calculation,
this proves that the comparison map loses no tangent-vector information. -/
theorem lieTangentToCoordinateRing_injective [IsAffine G.carrier] :
    Function.Injective
      (lieTangentToCoordinateRing (R := R) (G := G)) := by
  intro v w h
  apply LieTangent.ext
  letI : IsAffine G.overObj.left :=
    inferInstanceAs (IsAffine G.carrier)
  apply Over.OverMorphism.ext
  apply AlgebraicGeometry.ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (dnum R)).hom]
  exact tangentPullback_eq_of_lieTangentToCoordinateRing_eq h

/-- The two coordinate projections `R[ε₁,ε₂] → R[ε]` jointly detect ring
maps into the two-direction dual numbers.  This is the elementary algebraic
content of the dual-number pushout used in the tangent group law. -/
theorem dnum2_hom_ext {A : CommRingCat.{u}} {f g : A ⟶ dnum2 R}
    (hleft : f ≫ dmap21 R (lComb R 1 0) =
      g ≫ dmap21 R (lComb R 1 0))
    (hright : f ≫ dmap21 R (lComb R 0 1) =
      g ≫ dmap21 R (lComb R 0 1)) :
    f = g := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply TrivSqZeroExt.ext
  · have h := congrArg
      (fun z : dnum R => TrivSqZeroExt.fst z)
      (congrArg (fun q : A ⟶ dnum R => q.hom a) hleft)
    simpa [dmap21, lComb] using! h
  · apply Prod.ext
    · have h := congrArg
        (fun z : dnum R => TrivSqZeroExt.snd z)
        (congrArg (fun q : A ⟶ dnum R => q.hom a) hleft)
      simpa [dmap21, lComb] using! h
    · have h := congrArg
        (fun z : dnum R => TrivSqZeroExt.snd z)
        (congrArg (fun q : A ⟶ dnum R => q.hom a) hright)
      simpa [dmap21, lComb] using! h

/-- For an affine scheme target, two maps from the two-direction dual-number
scheme agree when their restrictions to both axes agree.  No group structure
on the affine target is used. -/
theorem dPt2_schemeHom_ext_of_isAffine {X : Scheme.{u}} [IsAffine X]
    {f g : (dPt2 R).left ⟶ X}
    (hleft : (tComb R 1 0).left ≫ f = (tComb R 1 0).left ≫ g)
    (hright : (tComb R 0 1).left ≫ f = (tComb R 0 1).left ≫ g) :
    f = g := by
  apply AlgebraicGeometry.ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (dnum2 R)).hom]
  apply dnum2_hom_ext
  · have h := congrArg Scheme.Hom.appTop hleft
    have hp := congrArg
      (fun q => q ≫ (Scheme.ΓSpecIso (dnum R)).hom) h
    simp only [Scheme.Hom.comp_appTop, tComb_left] at hp
    rw [Category.assoc,
      Scheme.ΓSpecIso_naturality (dmap21 R (lComb R 1 0))] at hp
    conv_rhs at hp =>
      rw [Category.assoc,
        Scheme.ΓSpecIso_naturality (dmap21 R (lComb R 1 0))]
    simpa only [Category.assoc] using! hp
  · have h := congrArg Scheme.Hom.appTop hright
    have hp := congrArg
      (fun q => q ≫ (Scheme.ΓSpecIso (dnum R)).hom) h
    simp only [Scheme.Hom.comp_appTop, tComb_left] at hp
    rw [Category.assoc,
      Scheme.ΓSpecIso_naturality (dmap21 R (lComb R 0 1))] at hp
    conv_rhs at hp =>
      rw [Category.assoc,
        Scheme.ΓSpecIso_naturality (dmap21 R (lComb R 0 1))]
    simpa only [Category.assoc] using! hp

/-- Two maps from the two-direction dual numbers into an arbitrary group
scheme agree if both land in one common affine open and agree on the two axes.
It is enough to know that the first-axis restriction of one map lands in the
open: the first-axis inclusion is a homeomorphism, and the first-axis equality
gives the same fact for the other map. -/
theorem dPt2_hom_ext_of_common_affineOpen
    {f g : dPt2 R ⟶ G.overObj}
    (U : G.carrier.Opens) (hUaff : IsAffineOpen U)
    (hleft : tComb R 1 0 ≫ f = tComb R 1 0 ≫ g)
    (hright : tComb R 0 1 ≫ f = tComb R 0 1 ≫ g)
    (hfaxis : (tComb R 1 0 ≫ f).left ⁻¹ᵁ U = ⊤) :
    f = g := by
  have hgaxis : (tComb R 1 0 ≫ g).left ⁻¹ᵁ U = ⊤ := by
    rw [← hleft]
    exact hfaxis
  have hfU : f.left ⁻¹ᵁ U = ⊤ := by
    rw [eq_top_iff]
    intro x _hx
    obtain ⟨y, rfl⟩ := (tComb_leftAxis_isHomeomorph R).surjective x
    change f.left ((tComb R 1 0).left y) ∈ U
    rw [← Scheme.Hom.comp_apply]
    exact hfaxis.ge trivial
  have hgU : g.left ⁻¹ᵁ U = ⊤ := by
    rw [eq_top_iff]
    intro x _hx
    obtain ⟨y, rfl⟩ := (tComb_leftAxis_isHomeomorph R).surjective x
    change g.left ((tComb R 1 0).left y) ∈ U
    rw [← Scheme.Hom.comp_apply]
    exact hgaxis.ge trivial
  let fl : (dPt2 R).left ⟶ U := IsOpenImmersion.lift U.ι f.left <| by
    simpa [Set.range_subset_iff] using! fun x hx ↦ hfU.ge hx
  let gl : (dPt2 R).left ⟶ U := IsOpenImmersion.lift U.ι g.left <| by
    simpa [Set.range_subset_iff] using! fun x hx ↦ hgU.ge hx
  have hfl : fl ≫ U.ι = f.left := IsOpenImmersion.lift_fac U.ι f.left _
  have hgl : gl ≫ U.ι = g.left := IsOpenImmersion.lift_fac U.ι g.left _
  letI : IsAffine U := hUaff
  have hlift : fl = gl := by
    apply dPt2_schemeHom_ext_of_isAffine
    · apply (cancel_mono U.ι).mp
      simpa only [Category.assoc, hfl, hgl] using!
        congrArg Over.Hom.left hleft
    · apply (cancel_mono U.ι).mp
      simpa only [Category.assoc, hfl, hgl] using!
        congrArg Over.Hom.left hright
  apply Over.OverMorphism.ext
  rw [← hfl, ← hgl, hlift]

/-- For an affine target, two morphisms out of the two-direction dual-number
scheme agree if they agree on both dual-number axes. -/
theorem dPt2_hom_ext_of_isAffine [IsAffine G.carrier]
    {f g : dPt2 R ⟶ G.overObj}
    (hleft : tComb R 1 0 ≫ f = tComb R 1 0 ≫ g)
    (hright : tComb R 0 1 ≫ f = tComb R 0 1 ≫ g) :
    f = g := by
  letI : IsAffine G.overObj.left :=
    inferInstanceAs (IsAffine G.carrier)
  apply Over.OverMorphism.ext
  apply dPt2_schemeHom_ext_of_isAffine
  · exact congrArg Over.Hom.left hleft
  · exact congrArg Over.Hom.left hright

/-- Every tangent vector to an affine commutative group scheme is
infinitesimally additive.  The proof uses the two-axis detection theorem for
`R[ε₁,ε₂]`; on each axis the assertion reduces to the tangent-vector condition
and the unit law. -/
theorem isInfinitesimallyAdditive_of_isAffine [IsAffine G.carrier]
    {v : dPt R ⟶ G.overObj} (hv : IsTangentVector v) :
    IsInfinitesimallyAdditive v := by
  unfold IsInfinitesimallyAdditive
  apply dPt2_hom_ext_of_isAffine
  · rw [← Category.assoc, tComb_tDiag, add_zero, tScale_one, Category.id_comp,
      MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      tComb_tInjLeft, tComb_tInjRight, tScale_one, Category.id_comp,
      tScale_zero, Category.assoc, hv, MonObj.comp_one, mul_one]
  · rw [← Category.assoc, tComb_tDiag, zero_add, tScale_one, Category.id_comp,
      MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      tComb_tInjLeft, tComb_tInjRight, tScale_one, Category.id_comp,
      tScale_zero, Category.assoc, hv, MonObj.comp_one, one_mul]

/-- **Over a local affine base, every based dual-number point of an arbitrary
commutative group scheme is infinitesimally additive.**

Choose one affine open containing the full identity section.  The
dual-number homeomorphism forces `v` into this open.  The two sides of the
additivity equation agree on both axes, while the first-axis homeomorphism
forces both two-direction maps into the same affine open; affine two-axis
detection then proves equality.  Thus no global affineness of the group scheme
is needed. -/
theorem isInfinitesimallyAdditive_of_isLocalRing [IsLocalRing R]
    {v : dPt R ⟶ G.overObj} (hv : IsTangentVector v) :
    IsInfinitesimallyAdditive v := by
  obtain ⟨U, hUaff, hUone⟩ :=
    LieTangent.exists_affineOpen_identitySection (R := R) (G := G)
  have hvU : v.left ⁻¹ᵁ U = ⊤ :=
    LieTangent.preimage_eq_top_of_isTangentVector hv U hUone
  unfold IsInfinitesimallyAdditive
  apply dPt2_hom_ext_of_common_affineOpen U hUaff
  · rw [← Category.assoc, tComb_tDiag, add_zero, tScale_one, Category.id_comp,
      MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      tComb_tInjLeft, tComb_tInjRight, tScale_one, Category.id_comp,
      tScale_zero, Category.assoc, hv, MonObj.comp_one, mul_one]
  · rw [← Category.assoc, tComb_tDiag, zero_add, tScale_one, Category.id_comp,
      MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      tComb_tInjLeft, tComb_tInjRight, tScale_one, Category.id_comp,
      tScale_zero, Category.assoc, hv, MonObj.comp_one, one_mul]
  · have haxis : tComb R 1 0 ≫ tDiag R ≫ v = v := by
      rw [← Category.assoc, tComb_tDiag, add_zero, tScale_one,
        Category.id_comp]
    rw [haxis]
    exact hvU

/-- The two-direction point whose first axis is `v` and second axis is `w`. -/
def tangentPair (v w : LieTangent R G) : dPt2 R ⟶ G.overObj :=
  (tInjLeft R ≫ v.hom) * (tInjRight R ≫ w.hom)

@[simp] theorem tComb_tangentPair_left (v w : LieTangent R G) :
    tComb R 1 0 ≫ tangentPair v w = v.hom := by
  rw [tangentPair, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
    tComb_tInjLeft, tComb_tInjRight, tScale_one, Category.id_comp,
    tScale_zero, Category.assoc, w.isTangentVector, MonObj.comp_one, mul_one]

@[simp] theorem tComb_tangentPair_right (v w : LieTangent R G) :
    tComb R 0 1 ≫ tangentPair v w = w.hom := by
  rw [tangentPair, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
    tComb_tInjLeft, tComb_tInjRight, tScale_one, Category.id_comp,
    tScale_zero, Category.assoc, v.isTangentVector, MonObj.comp_one, one_mul]

@[simp] theorem tComb_tangentPair_add (v w : LieTangent R G) :
    tComb R 1 1 ≫ tangentPair v w = (v + w).hom := by
  rw [tangentPair, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
    tComb_tInjLeft, tComb_tInjRight, tScale_one, Category.id_comp,
    LieTangent.hom_add]
  simp

/-! ## Formal lifting for smooth affine charts -/

/-- A smooth ring map has the infinitesimal lifting property in a form that
keeps all four structural ring maps explicit.  This is the affine algebraic
engine for lifting a based dual-number point through a smooth morphism. -/
theorem smoothRingHom_exists_lift_of_surjective_of_nilpotent
    {B A D C : Type u} [CommRing B] [CommRing A] [CommRing D] [CommRing C]
    (i : B →+* A) (j : B →+* D) (q : D →+* C) (a : A →+* C)
    (hi : i.Smooth) (hq : Function.Surjective q)
    (hnil : IsNilpotent (RingHom.ker q))
    (hcomm : a.comp i = q.comp j) :
    ∃ l : A →+* D, l.comp i = j ∧ q.comp l = a := by
  letI : Algebra B A := i.toAlgebra
  letI : Algebra B D := j.toAlgebra
  letI : Algebra B C := (q.comp j).toAlgebra
  let aAlg : A →ₐ[B] C :=
    { toRingHom := a
      commutes' := fun b => by
        have h := RingHom.congr_fun hcomm b
        simpa [RingHom.algebraMap_toAlgebra] using! h }
  let qAlg : D →ₐ[B] C :=
    { toRingHom := q
      commutes' := fun b => rfl }
  letI : Algebra.FormallySmooth B A := hi.toAlgebra.1
  let lAlg : A →ₐ[B] D :=
    Algebra.FormallySmooth.liftOfSurjective aAlg qAlg hq hnil
  refine ⟨lAlg.toRingHom, ?_, ?_⟩
  · apply RingHom.ext
    intro b
    exact lAlg.commutes b
  · exact congrArg AlgHom.toRingHom
      (Algebra.FormallySmooth.comp_liftOfSurjective aAlg qAlg hq hnil)

/-- Dual-number specialization of formal smoothness: a compatible point on
the reduction lifts to the dual numbers, while retaining its prescribed map
from the base algebra. -/
theorem smoothRingHom_exists_dualNumberLift
    {B A : Type u} [CommRing B] [CommRing A]
    (i : B →+* A) (j : B →+* dnum R) (a : A →+* R)
    (hi : i.Smooth) (hcomm : a.comp i = (dFst R).hom.comp j) :
    ∃ l : A →+* dnum R,
      l.comp i = j ∧ (dFst R).hom.comp l = a :=
  smoothRingHom_exists_lift_of_surjective_of_nilpotent
    i j (dFst R).hom a hi (dFst_surjective R)
      (dFst_ker_isNilpotent R) hcomm

/-- The point of an affine scheme classified by a ring map from its global
coordinate ring. -/
def affinePointOfRingHom (X : Scheme.{u}) (hX : IsAffine X)
    (D : CommRingCat.{u}) (l : Γ(X, ⊤) →+* D) : Spec D ⟶ X := by
  letI : IsAffine X := hX
  exact Spec.map (CommRingCat.ofHom l) ≫ inv X.toSpecΓ

@[simp] theorem affinePointOfRingHom_comp_toSpecΓ
    (X : Scheme.{u}) (hX : IsAffine X) (D : CommRingCat.{u})
    (l : Γ(X, ⊤) →+* D) :
    affinePointOfRingHom X hX D l ≫ X.toSpecΓ =
      Spec.map (CommRingCat.ofHom l) := by
  letI : IsAffine X := hX
  simp [affinePointOfRingHom]

/-- Pullback along the affine point recovers its classifying ring map. -/
theorem affinePointOfRingHom_pullback
    (X : Scheme.{u}) (hX : IsAffine X) (D : CommRingCat.{u})
    (l : Γ(X, ⊤) →+* D) :
    (affinePointOfRingHom X hX D l).appTop ≫
      (Scheme.ΓSpecIso D).hom = CommRingCat.ofHom l := by
  letI : IsAffine X := hX
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(X, ⊤)).hom]
  rw [← Scheme.toSpecΓ_appTop]
  conv_lhs =>
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop,
      affinePointOfRingHom_comp_toSpecΓ]
  rw [Scheme.ΓSpecIso_naturality]
  simp only [Scheme.toSpecΓ_appTop]
  all_goals try rfl

/-- A map into an affine scheme is determined by the induced map from global
coordinates to the source affine ring. -/
theorem affinePointOfRingHom_eq_of_pullback_eq
    (X : Scheme.{u}) (hX : IsAffine X) (D : CommRingCat.{u})
    (l : Γ(X, ⊤) →+* D) (q : Spec D ⟶ X)
    (hq : q.appTop ≫ (Scheme.ΓSpecIso D).hom = CommRingCat.ofHom l) :
    affinePointOfRingHom X hX D l = q := by
  letI : IsAffine X := hX
  apply AlgebraicGeometry.ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso D).hom,
    affinePointOfRingHom_pullback]
  exact hq.symm

/-- A smooth homomorphism of group schemes over a local affine base admits
compatible affine charts containing the full source and target identity
sections, and its coordinate-ring map on those charts is smooth. -/
theorem exists_smooth_affine_identity_chart_pair [IsLocalRing R]
    {H : CommGroupSchemeOver (Spec R)}
    (f : G.overObj ⟶ H.overObj) [IsMonHom f] [Smooth f.left] :
    ∃ (V : H.carrier.Opens) (U : G.carrier.Opens),
      IsAffineOpen V ∧ IsAffineOpen U ∧
      H.one ⁻¹ᵁ V = ⊤ ∧ G.one ⁻¹ᵁ U = ⊤ ∧
      ∃ e : U ≤ f.left ⁻¹ᵁ V,
        (f.left.resLE V U e).appTop.hom.Smooth := by
  obtain ⟨V, hVaff, U, hUaff, hxU, hUV, hsmooth⟩ :=
    Smooth.exists_isStandardSmooth f.left
      (G.one (IsLocalRing.closedPoint R))
  have hfone : G.one ≫ f.left = H.one := by
    have h := congrArg Over.Hom.left (IsMonHom.one_hom f)
    change η[G.overObj].left ≫ f.left = η[H.overObj].left at h
    simpa only [GroupSchemeOver.grpObj_one] using! h
  have hxV : H.one (IsLocalRing.closedPoint R) ∈ V := by
    have hx := hUV hxU
    change f.left (G.one (IsLocalRing.closedPoint R)) ∈ V at hx
    have heval := congrArg
      (fun g : Spec R ⟶ H.carrier => g (IsLocalRing.closedPoint R)) hfone
    have heval' : f.left (G.one (IsLocalRing.closedPoint R)) =
        H.one (IsLocalRing.closedPoint R) := by
      simpa [Scheme.Hom.comp_apply] using! heval
    rw [← heval']
    exact hx
  haveI : (RingHom.toMorphismProperty @RingHom.Smooth).RespectsIso :=
    (RingHom.toMorphismProperty_respectsIso_iff
      (P := @RingHom.Smooth)).mp
      RingHom.Smooth.propertyIsLocal.respectsIso
  have hres : (f.left.resLE V U hUV).appTop.hom.Smooth :=
    (MorphismProperty.arrow_mk_iso_iff
      (RingHom.toMorphismProperty @RingHom.Smooth)
      (arrowResLEAppIso f.left V U hUV)).mpr hsmooth.smooth
  refine ⟨V, U, hVaff, hUaff,
    Scheme.preimage_eq_top_of_closedPoint_mem H.one hxV,
    Scheme.preimage_eq_top_of_closedPoint_mem G.one hxU,
    hUV, hres⟩

/-! ## Pointed affine identity charts over a local base -/

namespace AffineIdentityChart

variable (U : G.carrier.Opens) (hUone : G.one ⁻¹ᵁ U = ⊤)

/-- The identity section, factored through an open which contains its entire
image. -/
def identityLift : Spec R ⟶ U :=
  IsOpenImmersion.lift U.ι G.one <| by
    simpa [Set.range_subset_iff] using! fun x hx ↦ hUone.ge hx

@[simp] theorem identityLift_comp_ι :
    identityLift U hUone ≫ U.ι = G.one :=
  IsOpenImmersion.lift_fac U.ι G.one _

/-- The `R`-algebra structure on the coordinate ring of the affine identity
chart. -/
def coordAlgebra : Algebra R Γ(U, ⊤) :=
  RingHom.toAlgebra
    (((Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ G.hom).appTop).hom)

/-- The coordinate ring of the affine identity chart, augmented by the
factored identity section. -/
def coordAug : AugmentedAlgebra.{u, u} R :=
  letI := coordAlgebra (R := R) (G := G) U
  { carrier := Γ(U, ⊤)
    aug :=
      { __ := ((identityLift U hUone).appTop ≫
          (Scheme.ΓSpecIso R).hom).hom
        commutes' := fun r => by
          have key : (Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ G.hom).appTop ≫
                (identityLift U hUone).appTop ≫
                (Scheme.ΓSpecIso R).hom = 𝟙 R := by
            rw [← Category.assoc ((U.ι ≫ G.hom).appTop),
              ← Scheme.Hom.comp_appTop]
            have hsec : identityLift U hUone ≫ U.ι ≫ G.hom = 𝟙 (Spec R) := by
              rw [← Category.assoc, identityLift_comp_ι, G.one_hom]
            rw [hsec]
            simp
          simpa using! congrArg (fun m : R ⟶ R => m.hom r) key } }

/-- Smoothness of the ambient group restricts to smoothness of the affine
identity chart, hence its coordinate algebra is smooth over `R`. -/
theorem coordAug_smooth (hUaff : IsAffineOpen U) [Smooth G.hom] :
    Algebra.Smooth R (coordAug (R := R) (G := G) U hUone).carrier := by
  letI : IsAffine U := hUaff
  letI : Smooth (U.ι ≫ G.hom) := inferInstance
  have htop : RingHom.Smooth (U.ι ≫ G.hom).appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp inferInstance
  rw [← RingHom.smooth_algebraMap]
  change RingHom.Smooth
    (((Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ G.hom).appTop).hom)
  exact RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)) htop

/-- Local finite presentation of the ambient group makes the coordinate
algebra of every affine identity chart finitely presented over the base. -/
theorem coordAug_finitePresentation (hUaff : IsAffineOpen U)
    [LocallyOfFinitePresentation G.hom] :
    Algebra.FinitePresentation R
      (coordAug (R := R) (G := G) U hUone).carrier := by
  letI : IsAffine U := hUaff
  letI : LocallyOfFinitePresentation (U.ι ≫ G.hom) := inferInstance
  have htop : RingHom.FinitePresentation (U.ι ≫ G.hom).appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine
      (P := @LocallyOfFinitePresentation)).mp inferInstance
  rw [← RingHom.finitePresentation_algebraMap]
  change RingHom.FinitePresentation
    (((Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ G.hom).appTop).hom)
  exact RingHom.FinitePresentation.comp
    htop (RingHom.FinitePresentation.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv))

/-- Over a noetherian base, an affine identity chart in a locally finitely
presented group has finite coordinate Lie algebra.  Smoothness is not needed
for this finiteness statement. -/
theorem lieAlg_finite_of_lfp (hUaff : IsAffineOpen U)
    [IsNoetherianRing R] [LocallyOfFinitePresentation G.hom] :
    Module.Finite R (coordAug (R := R) (G := G) U hUone).lieAlg := by
  letI : Algebra.FinitePresentation R
      (coordAug (R := R) (G := G) U hUone).carrier :=
    coordAug_finitePresentation U hUone hUaff
  letI : Algebra.FiniteType R
      (coordAug (R := R) (G := G) U hUone).carrier :=
    Algebra.FiniteType.of_finitePresentation
  letI : IsNoetherianRing
      (coordAug (R := R) (G := G) U hUone).carrier :=
    Algebra.FiniteType.isNoetherianRing R _
  exact AugmentedAlgebra.lieAlg_finite_of_noetherian
    (coordAug (R := R) (G := G) U hUone)

/-- The Lie module computed from a smooth affine identity chart is finite. -/
theorem lieAlg_finite (hUaff : IsAffineOpen U) [Smooth G.hom] :
    Module.Finite R (coordAug (R := R) (G := G) U hUone).lieAlg := by
  letI : Algebra.Smooth R (coordAug (R := R) (G := G) U hUone).carrier :=
    coordAug_smooth U hUone hUaff
  exact AugmentedAlgebra.lieAlg_finite_of_smooth
    (coordAug (R := R) (G := G) U hUone)

/-- The Lie module computed from a smooth affine identity chart is
projective. -/
theorem lieAlg_projective (hUaff : IsAffineOpen U) [Smooth G.hom] :
    Module.Projective R (coordAug (R := R) (G := G) U hUone).lieAlg := by
  letI : Algebra.Smooth R (coordAug (R := R) (G := G) U hUone).carrier :=
    coordAug_smooth U hUone hUaff
  exact AugmentedAlgebra.lieAlg_projective_of_smooth
    (coordAug (R := R) (G := G) U hUone)

/-- On a smooth affine identity chart over a PID, the canonical dualized
conormal comparison is actual scalar extension.  This is the linear-algebra
half of Lie base change on the chart; it leaves only the geometric
identification of conormal modules before and after base change. -/
theorem lieAlgBaseChangeToDualTensor_isBaseChange
    (hUaff : IsAffineOpen U) [Smooth G.hom] [IsDomain R]
    [IsPrincipalIdealRing R] (T : Type u) [CommRing T] [Algebra R T] :
    IsBaseChange T
      (AugmentedAlgebra.lieAlgBaseChangeToDualTensor T
        (coordAug (R := R) (G := G) U hUone)) := by
  letI : Algebra.Smooth R (coordAug (R := R) (G := G) U hUone).carrier :=
    coordAug_smooth U hUone hUaff
  exact AugmentedAlgebra.lieAlgBaseChangeToDualTensor_isBaseChange_of_smooth_pid
    T (coordAug (R := R) (G := G) U hUone)

/-- **Conormal base change on an affine identity chart.**  With no
smoothness, finiteness or flatness hypothesis, the conormal module of the
chart at the identity commutes with every scalar extension of the base. -/
theorem omegaBaseChangeMap_isBaseChange
    (T : Type u) [CommRing T] [Algebra R T] :
    IsBaseChange T
      (AugmentedAlgebra.omegaBaseChangeMap
        (coordAug (R := R) (G := G) U hUone) T) :=
  AugmentedAlgebra.omegaBaseChangeMap_isBaseChange
    (coordAug (R := R) (G := G) U hUone) T

/-- **Lie base change on a smooth affine identity chart over a PID.**  This is
the full geometric statement, not only its dualization half: the canonical
comparison exhibits the Lie algebra of the scalar-extended chart as
`T ⊗_R Lie(chart)`. -/
theorem lieAlgBaseChangeMap_isBaseChange
    (hUaff : IsAffineOpen U) [Smooth G.hom] [IsDomain R]
    [IsPrincipalIdealRing R] (T : Type u) [CommRing T] [Algebra R T] :
    IsBaseChange T
      (AugmentedAlgebra.lieAlgBaseChangeMap
        (coordAug (R := R) (G := G) U hUone) T) := by
  letI : Algebra.Smooth R (coordAug (R := R) (G := G) U hUone).carrier :=
    coordAug_smooth U hUone hUaff
  exact AugmentedAlgebra.lieAlgBaseChangeMap_isBaseChange_of_smooth_pid
    (coordAug (R := R) (G := G) U hUone) T

/-- A based dual-number point, uniquely factored through the affine identity
chart. -/
def tangentLift [IsLocalRing R]
    {w : dPt R ⟶ G.overObj} (hw : IsTangentVector w) :
    (dPt R).left ⟶ U :=
  IsOpenImmersion.lift U.ι w.left <| by
    have htop := LieTangent.preimage_eq_top_of_isTangentVector hw U hUone
    simpa [Set.range_subset_iff] using! fun x hx ↦ htop.ge hx

@[simp] theorem tangentLift_comp_ι [IsLocalRing R]
    {w : dPt R ⟶ G.overObj} (hw : IsTangentVector w) :
    tangentLift U hUone hw ≫ U.ι = w.left :=
  IsOpenImmersion.lift_fac U.ι w.left _

/-- Reduction of the factored tangent point is the factored identity section. -/
theorem zeroSec_comp_tangentLift [IsLocalRing R]
    {w : dPt R ⟶ G.overObj} (hw : IsTangentVector w) :
    (zeroSec R).left ≫ tangentLift U hUone hw = identityLift U hUone := by
  apply (cancel_mono U.ι).mp
  rw [Category.assoc, tangentLift_comp_ι,
    identityLift_comp_ι]
  exact congrArg Over.Hom.left hw

/-- Pullback of affine-chart coordinates along an intrinsic tangent vector. -/
def tangentPullback [IsLocalRing R] (v : LieTangent R G) :
    Γ(U, ⊤) ⟶ dnum R :=
  (tangentLift U hUone v.isTangentVector).appTop ≫
    (Scheme.ΓSpecIso (dnum R)).hom

/-- The chart-coordinate pullback respects the `R`-algebra structures. -/
theorem tangentPullback_algebraMap [IsLocalRing R]
    (v : LieTangent R G) :
    ((Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ G.hom).appTop) ≫
      tangentPullback U hUone v = dInl R := by
  rw [tangentPullback, Category.assoc,
    ← Category.assoc ((U.ι ≫ G.hom).appTop),
    ← Scheme.Hom.comp_appTop]
  have hw : tangentLift U hUone v.isTangentVector ≫ U.ι ≫ G.hom =
      Spec.map (dInl R) := by
    rw [← Category.assoc, tangentLift_comp_ι]
    exact Over.w v.hom
  rw [hw, Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]

/-- The constant component of chart-coordinate pullback is the chart
augmentation. -/
theorem tangentPullback_dFst [IsLocalRing R]
    (v : LieTangent R G) :
    tangentPullback U hUone v ≫ dFst R =
      (identityLift U hUone).appTop ≫ (Scheme.ΓSpecIso R).hom := by
  rw [tangentPullback, Category.assoc, ← Scheme.ΓSpecIso_naturality,
    ← Category.assoc, ← Scheme.Hom.comp_appTop]
  have hz := congrArg Scheme.Hom.appTop
    (zeroSec_comp_tangentLift U hUone v.isTangentVector)
  simpa using! congrArg
    (fun q : Γ(U, ⊤) ⟶ Γ(Spec R, ⊤) =>
      q ≫ (Scheme.ΓSpecIso R).hom) hz

/-- The infinitesimal component of chart-coordinate pullback. -/
def affineDerivation [IsLocalRing R] (v : LieTangent R G) :
    (coordAug (R := R) (G := G) U hUone).carrier →ₗ[R] R where
  toFun a := TrivSqZeroExt.snd (tangentPullback U hUone v a)
  map_add' a b := by
    rw [map_add]
    exact TrivSqZeroExt.snd_add _ _
  map_smul' r a := by
    rw [Algebra.smul_def, RingHom.map_mul]
    have hr : tangentPullback U hUone v
        (algebraMap R (coordAug (R := R) (G := G) U hUone).carrier r) =
        TrivSqZeroExt.inl r := by
      have h := congrArg (fun m : R ⟶ dnum R => m.hom r)
        (tangentPullback_algebraMap U hUone v)
      simpa [coordAug, coordAlgebra, RingHom.algebraMap_toAlgebra] using! h
    rw [hr]
    simp [TrivSqZeroExt.snd_mul]

/-- The constant component of a chart-coordinate tangent pullback is its
augmentation value. -/
theorem fst_tangentPullback [IsLocalRing R] (v : LieTangent R G)
    (a : (coordAug (R := R) (G := G) U hUone).carrier) :
    TrivSqZeroExt.fst (tangentPullback U hUone v a) =
      (coordAug (R := R) (G := G) U hUone).aug a := by
  have h := congrArg (fun m : Γ(U, ⊤) ⟶ R => m.hom a)
    (tangentPullback_dFst U hUone v)
  simpa [dFst, coordAug] using! h

/-- The chart derivation kills products in the square of the augmentation
ideal. -/
theorem affineDerivation_mul_eq_zero [IsLocalRing R]
    (v : LieTangent R G)
    (a : (coordAug (R := R) (G := G) U hUone).carrier)
    (ha : a ∈ (coordAug (R := R) (G := G) U hUone).augIdeal)
    (b : (coordAug (R := R) (G := G) U hUone).carrier)
    (hb : b ∈ (coordAug (R := R) (G := G) U hUone).augIdeal) :
    affineDerivation U hUone v (a * b) = 0 := by
  have ha' : TrivSqZeroExt.fst (tangentPullback U hUone v a) = 0 := by
    rw [fst_tangentPullback U hUone v]
    exact ha
  have hb' : TrivSqZeroExt.fst (tangentPullback U hUone v b) = 0 := by
    rw [fst_tangentPullback U hUone v]
    exact hb
  show TrivSqZeroExt.snd (tangentPullback U hUone v (a * b)) = 0
  rw [RingHom.map_mul]
  simp [TrivSqZeroExt.snd_mul, ha', hb']

/-- The intrinsic tangent vector as a functional on the cotangent module of
the affine identity chart. -/
def toLieAlg [IsLocalRing R] (v : LieTangent R G) :
    (coordAug (R := R) (G := G) U hUone).lieAlg :=
  AugmentedAlgebra.omegaLift (coordAug (R := R) (G := G) U hUone) R
    (affineDerivation U hUone v) (affineDerivation_mul_eq_zero U hUone v)

@[simp] theorem toLieAlg_toCotangent [IsLocalRing R]
    (v : LieTangent R G)
    (x : (coordAug (R := R) (G := G) U hUone).augIdeal) :
    toLieAlg U hUone v
        ((coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent x) =
      TrivSqZeroExt.snd (tangentPullback U hUone v x.1) := rfl

/-- The infinitesimal component on every chart coordinate is recovered from
the cotangent functional. -/
theorem snd_tangentPullback_eq_toLieAlg_universalDerivation [IsLocalRing R]
    (v : LieTangent R G)
    (a : (coordAug (R := R) (G := G) U hUone).carrier) :
    TrivSqZeroExt.snd (tangentPullback U hUone v a) =
      toLieAlg U hUone v
        ((coordAug (R := R) (G := G) U hUone).universalAugDerivation a) := by
  rw [AugmentedAlgebra.universalAugDerivation_apply,
    toLieAlg_toCotangent]
  change TrivSqZeroExt.snd (tangentPullback U hUone v a) =
    TrivSqZeroExt.snd (tangentPullback U hUone v
      (a - algebraMap R (coordAug (R := R) (G := G) U hUone).carrier
        ((coordAug (R := R) (G := G) U hUone).aug a)))
  rw [map_sub]
  have hscalar : tangentPullback U hUone v
      (algebraMap R (coordAug (R := R) (G := G) U hUone).carrier
        ((coordAug (R := R) (G := G) U hUone).aug a)) =
      TrivSqZeroExt.inl ((coordAug (R := R) (G := G) U hUone).aug a) := by
    have h := congrArg
      (fun m : R ⟶ dnum R =>
        m.hom ((coordAug (R := R) (G := G) U hUone).aug a))
      (tangentPullback_algebraMap U hUone v)
    simpa [coordAug, coordAlgebra, RingHom.algebraMap_toAlgebra] using! h
  rw [hscalar]
  simp

/-- Equality of chart cotangent functionals determines the entire
dual-number pullback on chart coordinates. -/
theorem tangentPullback_eq_of_toLieAlg_eq [IsLocalRing R]
    {v w : LieTangent R G} (h : toLieAlg U hUone v = toLieAlg U hUone w) :
    tangentPullback U hUone v = tangentPullback U hUone w := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply TrivSqZeroExt.ext
  · rw [fst_tangentPullback U hUone v, fst_tangentPullback U hUone w]
  · rw [snd_tangentPullback_eq_toLieAlg_universalDerivation,
      snd_tangentPullback_eq_toLieAlg_universalDerivation, h]

/-- The pointed-affine-chart comparison is injective: a tangent vector is
determined by its functional on the chart cotangent module. -/
theorem toLieAlg_injective [IsLocalRing R] (hUaff : IsAffineOpen U) :
    Function.Injective (toLieAlg (R := R) (G := G) U hUone) := by
  intro v w h
  have hpull := tangentPullback_eq_of_toLieAlg_eq U hUone h
  have hlift : tangentLift U hUone v.isTangentVector =
      tangentLift U hUone w.isTangentVector := by
    letI : IsAffine U := hUaff
    apply AlgebraicGeometry.ext_of_isAffine
    rw [← cancel_mono (Scheme.ΓSpecIso (dnum R)).hom]
    exact hpull
  apply LieTangent.ext
  apply Over.OverMorphism.ext
  rw [← tangentLift_comp_ι U hUone v.isTangentVector,
    ← tangentLift_comp_ι U hUone w.isTangentVector, hlift]

/-- The dual-number ring map attached to a chart cotangent functional, with
the chart's canonical coordinate-ring instance made explicit. -/
def fromLieAlgRingHom
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    Γ(U, ⊤) →+* dnum R := by
  let f := (coordAug (R := R) (G := G) U hUone).tangentAlgHom ell
  exact
    { toFun := f
      map_one' := f.map_one
      map_mul' := f.map_mul
      map_zero' := f.map_zero
      map_add' := f.map_add }

/-- The affine chart point constructed from a cotangent functional. -/
def fromLieAlgChartLeft (hUaff : IsAffineOpen U)
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    Spec (dnum R) ⟶ U := by
  letI : IsAffine U := hUaff
  exact Spec.map (CommRingCat.ofHom (fromLieAlgRingHom U hUone ell)) ≫
    inv (U : Scheme).toSpecΓ

@[simp] theorem fromLieAlgChartLeft_comp_toSpecΓ
    (hUaff : IsAffineOpen U)
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    fromLieAlgChartLeft U hUone hUaff ell ≫ (U : Scheme).toSpecΓ =
      Spec.map (CommRingCat.ofHom (fromLieAlgRingHom U hUone ell)) := by
  letI : IsAffine U := hUaff
  simp [fromLieAlgChartLeft]

/-- The chart point constructed from a functional lies over `Spec R`. -/
theorem fromLieAlgChartLeft_over (hUaff : IsAffineOpen U)
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    fromLieAlgChartLeft U hUone hUaff ell ≫ U.ι ≫ G.hom =
      Spec.map (dInl R) := by
  letI : IsAffine U := hUaff
  rw [← cancel_mono (Spec R).toSpecΓ]
  rw [Category.assoc, Scheme.toSpecΓ_naturality]
  rw [← Category.assoc, fromLieAlgChartLeft_comp_toSpecΓ]
  rw [← Spec.map_comp, Scheme.toSpecΓ_naturality]
  rw [show (Spec (dnum R)).toSpecΓ =
      Spec.map (Scheme.ΓSpecIso (dnum R)).hom from
    Scheme.isoSpec_Spec_hom (dnum R)]
  rw [← Spec.map_comp, Spec.map_inj, Scheme.ΓSpecIso_naturality]
  rw [← cancel_epi (Scheme.ΓSpecIso R).inv]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  have hSimpa := ((coordAug (R := R) (G := G) U hUone).tangentAlgHom ell).commutes r
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
      CommRingCat.comp_apply, CommRingCat.coe_of,
      coordAug, coordAlgebra, dInl] at hSimpa ⊢
  exact hSimpa

/-- The chart point reduces to the factored identity section. -/
theorem fromLieAlgChartLeft_based (hUaff : IsAffineOpen U)
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    Spec.map (dFst R) ≫ fromLieAlgChartLeft U hUone hUaff ell =
      identityLift U hUone := by
  letI : IsAffine U := hUaff
  apply AlgebraicGeometry.ext_of_isAffine
  change (Spec.map (dFst R) ≫
    fromLieAlgChartLeft U hUone hUaff ell).appTop =
      (identityLift U hUone).appTop
  rw [Scheme.Hom.comp_appTop]
  rw [← cancel_mono (Scheme.ΓSpecIso R).hom]
  rw [Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(U, ⊤)).hom]
  rw [← Scheme.toSpecΓ_appTop]
  have hc := congrArg Scheme.Hom.appTop
    (fromLieAlgChartLeft_comp_toSpecΓ U hUone hUaff ell)
  simp only [Scheme.Hom.comp_appTop] at hc
  rw [Category.assoc
      (fromLieAlgChartLeft U hUone hUaff ell).appTop
      (Scheme.ΓSpecIso (dnum R)).hom (dFst R)]
  rw [← Category.assoc (U : Scheme).toSpecΓ.appTop
      (fromLieAlgChartLeft U hUone hUaff ell).appTop
      ((Scheme.ΓSpecIso (dnum R)).hom ≫ dFst R), hc]
  rw [← Category.assoc
      (Spec.map (CommRingCat.ofHom (fromLieAlgRingHom U hUone ell))).appTop
      (Scheme.ΓSpecIso (dnum R)).hom (dFst R)]
  rw [Scheme.ΓSpecIso_naturality]
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(U, ⊤)).inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    Scheme.toSpecΓ_appTop]
  try erw [Iso.inv_hom_id_assoc]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change TrivSqZeroExt.fst
      ((coordAug (R := R) (G := G) U hUone).tangentAlgHom ell a) =
    (coordAug (R := R) (G := G) U hUone).aug a
  exact AugmentedAlgebra.tangentAlgHom_fst
    (coordAug (R := R) (G := G) U hUone) ell a

/-- The functional gives a based point of the ambient group scheme. -/
def fromLieAlgOver (hUaff : IsAffineOpen U)
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    dPt R ⟶ G.overObj :=
  Over.homMk (fromLieAlgChartLeft U hUone hUaff ell ≫ U.ι)
    (fromLieAlgChartLeft_over U hUone hUaff ell)

theorem isTangentVector_fromLieAlgOver (hUaff : IsAffineOpen U)
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    IsTangentVector (fromLieAlgOver U hUone hUaff ell) := by
  apply Over.OverMorphism.ext
  show Spec.map (dFst R) ≫
      fromLieAlgChartLeft U hUone hUaff ell ≫ U.ι = G.one
  rw [← Category.assoc, fromLieAlgChartLeft_based,
    identityLift_comp_ι]

/-- A chart cotangent functional as an intrinsic tangent vector of the
ambient group.  Infinitesimal additivity is automatic over the local base. -/
def fromLieAlg [IsLocalRing R] (hUaff : IsAffineOpen U)
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    LieTangent R G :=
  LieTangent.mk (fromLieAlgOver U hUone hUaff ell)
    (isTangentVector_fromLieAlgOver U hUone hUaff ell)
    (isInfinitesimallyAdditive_of_isLocalRing
      (isTangentVector_fromLieAlgOver U hUone hUaff ell))

/-- Pulling chart coordinates back along the constructed point recovers the
dual-number algebra map used in its construction. -/
theorem tangentPullback_fromLieAlg [IsLocalRing R]
    (hUaff : IsAffineOpen U)
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    tangentPullback U hUone (fromLieAlg U hUone hUaff ell) =
      CommRingCat.ofHom (fromLieAlgRingHom U hUone ell) := by
  have hlift : tangentLift U hUone
      (fromLieAlg U hUone hUaff ell).isTangentVector =
      fromLieAlgChartLeft U hUone hUaff ell := by
    unfold tangentLift
    symm
    apply IsOpenImmersion.lift_uniq
    rfl
  rw [tangentPullback, hlift]
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(U, ⊤)).hom]
  rw [← Scheme.toSpecΓ_appTop]
  conv_lhs =>
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop,
      fromLieAlgChartLeft_comp_toSpecΓ]
  rw [Scheme.ΓSpecIso_naturality]
  simp only [Scheme.toSpecΓ_appTop]
  all_goals try rfl

/-- The chart comparison maps the constructed tangent vector back to the
original cotangent functional. -/
theorem toLieAlg_fromLieAlg [IsLocalRing R] (hUaff : IsAffineOpen U)
    (ell : (coordAug (R := R) (G := G) U hUone).lieAlg) :
    toLieAlg U hUone (fromLieAlg U hUone hUaff ell) = ell := by
  apply LinearMap.ext
  intro m
  obtain ⟨x, rfl⟩ :=
    (coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent_surjective m
  rw [toLieAlg_toCotangent]
  rw [tangentPullback_fromLieAlg]
  exact AugmentedAlgebra.tangentAlgHom_snd_of_augIdeal
    (coordAug (R := R) (G := G) U hUone) ell x

/-- The pointed-affine-chart comparison is surjective. -/
theorem toLieAlg_surjective [IsLocalRing R] (hUaff : IsAffineOpen U) :
    Function.Surjective (toLieAlg (R := R) (G := G) U hUone) := by
  intro ell
  exact ⟨fromLieAlg U hUone hUaff ell,
    toLieAlg_fromLieAlg U hUone hUaff ell⟩

/-- The intrinsic-to-chart comparison respects scalar multiplication. -/
@[simp] theorem toLieAlg_smul [IsLocalRing R] (r : R)
    (v : LieTangent R G) :
    toLieAlg U hUone (r • v) = r • toLieAlg U hUone v := by
  apply LinearMap.ext
  intro m
  obtain ⟨x, rfl⟩ :=
    (coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent_surjective m
  rw [toLieAlg_toCotangent]
  simp only [LinearMap.smul_apply]
  rw [toLieAlg_toCotangent]
  have hlift : tangentLift U hUone (r • v).isTangentVector =
      (tScale R r).left ≫ tangentLift U hUone v.isTangentVector := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, tangentLift_comp_ι, tangentLift_comp_ι]
    rfl
  have hpull : tangentPullback U hUone (r • v) =
      tangentPullback U hUone v ≫ dmap11 R (lScale R r) := by
    rw [tangentPullback, tangentPullback, hlift,
      Scheme.Hom.comp_appTop, tScale_left, Category.assoc,
      Scheme.ΓSpecIso_naturality]
    simp only [Category.assoc]
  rw [show tangentPullback U hUone (r • v) x.1 =
      dmap11 R (lScale R r) (tangentPullback U hUone v x.1) from by
    rw [hpull]
    rfl]
  simp [dmap11, lScale]

/-- The two-direction tangent pair, factored through the affine identity
chart.  The first-axis inclusion is a homeomorphism, so containment of the
first tangent vector in the chart forces containment of the whole pair. -/
def tangentPairLift [IsLocalRing R] (v w : LieTangent R G) :
    (dPt2 R).left ⟶ U :=
  IsOpenImmersion.lift U.ι (tangentPair v w).left <| by
    have hvU : v.hom.left ⁻¹ᵁ U = ⊤ :=
      LieTangent.preimage_eq_top_of_isTangentVector v.isTangentVector U hUone
    have hpairU : (tangentPair v w).left ⁻¹ᵁ U = ⊤ := by
      rw [eq_top_iff]
      intro x _hx
      obtain ⟨y, rfl⟩ := (tComb_leftAxis_isHomeomorph R).surjective x
      change (tangentPair v w).left ((tComb R 1 0).left y) ∈ U
      rw [← Scheme.Hom.comp_apply]
      have haxis := congrArg Over.Hom.left (tComb_tangentPair_left v w)
      simp only [Over.comp_left] at haxis
      rw [haxis]
      exact hvU.ge trivial
    simpa [Set.range_subset_iff] using! fun x hx ↦ hpairU.ge hx

@[simp] theorem tangentPairLift_comp_ι [IsLocalRing R]
    (v w : LieTangent R G) :
    tangentPairLift U hUone v w ≫ U.ι = (tangentPair v w).left :=
  IsOpenImmersion.lift_fac U.ι (tangentPair v w).left _

theorem tComb_tangentPairLift_left [IsLocalRing R]
    (v w : LieTangent R G) :
    (tComb R 1 0).left ≫ tangentPairLift U hUone v w =
      tangentLift U hUone v.isTangentVector := by
  apply (cancel_mono U.ι).mp
  rw [Category.assoc, tangentPairLift_comp_ι, tangentLift_comp_ι]
  exact congrArg Over.Hom.left (tComb_tangentPair_left v w)

theorem tComb_tangentPairLift_right [IsLocalRing R]
    (v w : LieTangent R G) :
    (tComb R 0 1).left ≫ tangentPairLift U hUone v w =
      tangentLift U hUone w.isTangentVector := by
  apply (cancel_mono U.ι).mp
  rw [Category.assoc, tangentPairLift_comp_ι, tangentLift_comp_ι]
  exact congrArg Over.Hom.left (tComb_tangentPair_right v w)

theorem tComb_tangentPairLift_add [IsLocalRing R]
    (v w : LieTangent R G) :
    (tComb R 1 1).left ≫ tangentPairLift U hUone v w =
      tangentLift U hUone (v + w).isTangentVector := by
  apply (cancel_mono U.ι).mp
  rw [Category.assoc, tangentPairLift_comp_ι, tangentLift_comp_ι]
  exact congrArg Over.Hom.left (tComb_tangentPair_add v w)

/-- Pullback of chart coordinates along the factored two-direction pair. -/
def tangentPairPullback2 [IsLocalRing R] (v w : LieTangent R G) :
    Γ(U, ⊤) ⟶ dnum2 R :=
  (tangentPairLift U hUone v w).appTop ≫
    (Scheme.ΓSpecIso (dnum2 R)).hom

theorem tangentPullback_tangentPair_axis [IsLocalRing R]
    (v w : LieTangent R G) (r s : R)
    (haxis : (tComb R r s).left ≫ tangentPairLift U hUone v w =
      tangentLift U hUone (r • v + s • w).isTangentVector) :
    tangentPullback U hUone (r • v + s • w) =
      tangentPairPullback2 U hUone v w ≫ dmap21 R (lComb R r s) := by
  rw [tangentPullback, ← haxis, Scheme.Hom.comp_appTop,
    tComb_left, Category.assoc,
    Scheme.ΓSpecIso_naturality, tangentPairPullback2,
    Category.assoc]

/-- The intrinsic-to-chart comparison respects addition. -/
@[simp] theorem toLieAlg_add [IsLocalRing R] (v w : LieTangent R G) :
    toLieAlg U hUone (v + w) =
      toLieAlg U hUone v + toLieAlg U hUone w := by
  apply LinearMap.ext
  intro m
  obtain ⟨x, rfl⟩ :=
    (coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent_surjective m
  rw [toLieAlg_toCotangent]
  simp only [LinearMap.add_apply]
  rw [toLieAlg_toCotangent, toLieAlg_toCotangent]
  have hadd : tangentPullback U hUone (v + w) =
      tangentPairPullback2 U hUone v w ≫ dmap21 R (lComb R 1 1) := by
    simpa only [one_smul] using!
      tangentPullback_tangentPair_axis U hUone v w 1 1
        (by simpa only [one_smul] using!
          tComb_tangentPairLift_add U hUone v w)
  have hleft : tangentPullback U hUone v =
      tangentPairPullback2 U hUone v w ≫ dmap21 R (lComb R 1 0) := by
    simpa using! tangentPullback_tangentPair_axis U hUone v w 1 0
      (by simpa using! tComb_tangentPairLift_left U hUone v w)
  have hright : tangentPullback U hUone w =
      tangentPairPullback2 U hUone v w ≫ dmap21 R (lComb R 0 1) := by
    simpa using! tangentPullback_tangentPair_axis U hUone v w 0 1
      (by simpa using! tComb_tangentPairLift_right U hUone v w)
  rw [hadd, hleft, hright]
  simp [dmap21, lComb]

/-- The pointed affine identity chart gives the intrinsic tangent module. -/
def linearEquiv [IsLocalRing R] (hUaff : IsAffineOpen U) :
    LieTangent R G ≃ₗ[R]
      (coordAug (R := R) (G := G) U hUone).lieAlg :=
  LinearEquiv.ofBijective
    { toFun := toLieAlg U hUone
      map_add' := toLieAlg_add U hUone
      map_smul' := toLieAlg_smul U hUone }
    ⟨toLieAlg_injective U hUone hUaff,
      toLieAlg_surjective U hUone hUaff⟩

/-- Smoothness makes the intrinsic tangent module finite even when the group
scheme itself is non-affine. -/
theorem lieTangent_finite [IsLocalRing R]
    (hUone : G.one ⁻¹ᵁ U = ⊤) (hUaff : IsAffineOpen U)
    [Smooth G.hom] : Module.Finite R (LieTangent R G) := by
  letI : Module.Finite R
      (coordAug (R := R) (G := G) U hUone).lieAlg :=
    lieAlg_finite U hUone hUaff
  exact Module.Finite.equiv (linearEquiv U hUone hUaff).symm

/-- Local finite presentation over a noetherian local base already makes the
intrinsic tangent module finite.  The proof computes it on one affine
identity chart and uses no smoothness of the group. -/
theorem lieTangent_finite_of_lfp [IsLocalRing R] [IsNoetherianRing R]
    (hUone : G.one ⁻¹ᵁ U = ⊤) (hUaff : IsAffineOpen U)
    [LocallyOfFinitePresentation G.hom] :
    Module.Finite R (LieTangent R G) := by
  letI : Module.Finite R
      (coordAug (R := R) (G := G) U hUone).lieAlg :=
    lieAlg_finite_of_lfp U hUone hUaff
  exact Module.Finite.equiv (linearEquiv U hUone hUaff).symm

/-- Over a domain, the intrinsic tangent module is torsion-free.  On an
affine identity chart it embeds (in fact, is equivalent) to the dual of the
chart cotangent module, and a module of linear maps into the domain is
torsion-free. -/
theorem lieTangent_isTorsionFree [IsLocalRing R] [IsDomain R]
    (hUone : G.one ⁻¹ᵁ U = ⊤) (hUaff : IsAffineOpen U) :
    Module.IsTorsionFree R (LieTangent R G) := by
  let e := linearEquiv U hUone hUaff
  exact Function.Injective.moduleIsTorsionFree (R := R) (fun x ↦ e x)
    e.injective (fun r m ↦ e.map_smul r m)

/-- Smoothness makes the intrinsic tangent module projective even when the
group scheme itself is non-affine. -/
theorem lieTangent_projective [IsLocalRing R]
    (hUone : G.one ⁻¹ᵁ U = ⊤) (hUaff : IsAffineOpen U)
    [Smooth G.hom] : Module.Projective R (LieTangent R G) := by
  letI : Module.Projective R
      (coordAug (R := R) (G := G) U hUone).lieAlg :=
    lieAlg_projective U hUone hUaff
  exact Module.Projective.of_equiv (linearEquiv U hUone hUaff).symm

end AffineIdentityChart

/-! ## Smooth homomorphisms are surjective on intrinsic tangent spaces -/

/-- **A smooth homomorphism of commutative group schemes over a local affine
base is surjective on intrinsic Lie tangent modules.**

Choose compatible affine identity charts on source and target.  A tangent
vector on the target is a based dual-number point of the target chart.  Formal
smoothness of the induced coordinate-ring map lifts that point through the
square-zero reduction `R[ε] → R`, with the prescribed source identity as its
reduction.  The lifted point is therefore a tangent vector of the source; over
a local base its infinitesimal additivity is automatic. -/
theorem lieTangentMap_surjective_of_smooth [IsLocalRing R]
    {H : CommGroupSchemeOver (Spec R)}
    (f : G.overObj ⟶ H.overObj) [IsMonHom f] [Smooth f.left] :
    Function.Surjective (lieTangentMap f) := by
  intro v
  obtain ⟨V, U, hVaff, hUaff, hVone, hUone, e, hsmooth⟩ :=
    exists_smooth_affine_identity_chart_pair f
  let fUV : (U : Scheme) ⟶ (V : Scheme) := f.left.resLE V U e
  let j : Γ(V, ⊤) ⟶ dnum R :=
    AffineIdentityChart.tangentPullback V hVone v
  let a : Γ(U, ⊤) ⟶ R :=
    (AffineIdentityChart.identityLift U hUone).appTop ≫
      (Scheme.ΓSpecIso R).hom
  have hcomm : a.hom.comp fUV.appTop.hom =
      (dFst R).hom.comp j.hom := by
    apply RingHom.ext
    intro x
    change a (fUV.appTop x) = dFst R (j x)
    have hfv : fUV ≫ V.ι = U.ι ≫ f.left :=
      Scheme.Hom.resLE_comp_ι f.left e
    have hfone : G.one ≫ f.left = H.one := by
      have h := congrArg Over.Hom.left (IsMonHom.one_hom f)
      change η[G.overObj].left ≫ f.left = η[H.overObj].left at h
      simpa only [GroupSchemeOver.grpObj_one] using! h
    have hident : AffineIdentityChart.identityLift U hUone ≫ fUV =
        AffineIdentityChart.identityLift V hVone := by
      apply (cancel_mono V.ι).mp
      rw [Category.assoc, hfv, ← Category.assoc,
        AffineIdentityChart.identityLift_comp_ι,
        hfone, AffineIdentityChart.identityLift_comp_ι]
    have hjred := AffineIdentityChart.tangentPullback_dFst V hVone v
    have happ := congrArg Scheme.Hom.appTop hident
    have happ' : fUV.appTop ≫
        (AffineIdentityChart.identityLift U hUone).appTop =
          (AffineIdentityChart.identityLift V hVone).appTop := by
      simpa only [Scheme.Hom.comp_appTop] using! happ
    change
      (((AffineIdentityChart.identityLift U hUone).appTop ≫
          (Scheme.ΓSpecIso R).hom).hom.comp fUV.appTop.hom) x =
        ((dFst R).hom.comp j.hom) x
    rw [RingHom.comp_apply, RingHom.comp_apply]
    change
      ((fUV.appTop ≫ (AffineIdentityChart.identityLift U hUone).appTop ≫
          (Scheme.ΓSpecIso R).hom) x) =
        ((j ≫ dFst R) x)
    rw [← Category.assoc, happ']
    exact congrArg (fun q : Γ(V, ⊤) ⟶ R => q x) hjred.symm
  obtain ⟨l, hl, hl0⟩ := smoothRingHom_exists_dualNumberLift
    fUV.appTop.hom j.hom a.hom hsmooth hcomm
  let q : Spec (dnum R) ⟶ U :=
    affinePointOfRingHom U hUaff (dnum R) l
  have hq_pullback : q.appTop ≫ (Scheme.ΓSpecIso (dnum R)).hom =
      CommRingCat.ofHom l :=
    affinePointOfRingHom_pullback U hUaff (dnum R) l
  have hqV_pullback : (q ≫ fUV).appTop ≫
      (Scheme.ΓSpecIso (dnum R)).hom = CommRingCat.ofHom j.hom := by
    rw [Scheme.Hom.comp_appTop, Category.assoc, hq_pullback]
    exact congrArg CommRingCat.ofHom hl
  have htV_pullback :
      (AffineIdentityChart.tangentLift V hVone v.isTangentVector).appTop ≫
          (Scheme.ΓSpecIso (dnum R)).hom = CommRingCat.ofHom j.hom := by
    rfl
  have hqV : q ≫ fUV =
      AffineIdentityChart.tangentLift V hVone v.isTangentVector := by
    have h1 := affinePointOfRingHom_eq_of_pullback_eq
      V hVaff (dnum R) j.hom (q ≫ fUV) hqV_pullback
    have h2 := affinePointOfRingHom_eq_of_pullback_eq
      V hVaff (dnum R) j.hom
        (AffineIdentityChart.tangentLift V hVone v.isTangentVector)
        htV_pullback
    exact h1.symm.trans h2
  have hqf : q ≫ U.ι ≫ f.left = v.hom.left := by
    rw [← Scheme.Hom.resLE_comp_ι f.left e, ← Category.assoc, hqV,
      AffineIdentityChart.tangentLift_comp_ι]
  have hq0_pullback : (Spec.map (dFst R) ≫ q).appTop ≫
      (Scheme.ΓSpecIso R).hom = CommRingCat.ofHom a.hom := by
    rw [Scheme.Hom.comp_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality, ← Category.assoc, hq_pullback]
    exact congrArg CommRingCat.ofHom hl0
  have hidU_pullback :
      (AffineIdentityChart.identityLift U hUone).appTop ≫
          (Scheme.ΓSpecIso R).hom = CommRingCat.ofHom a.hom := by
    rfl
  have hq0 : Spec.map (dFst R) ≫ q =
      AffineIdentityChart.identityLift U hUone := by
    have h1 := affinePointOfRingHom_eq_of_pullback_eq
      U hUaff R a.hom (Spec.map (dFst R) ≫ q) hq0_pullback
    have h2 := affinePointOfRingHom_eq_of_pullback_eq
      U hUaff R a.hom (AffineIdentityChart.identityLift U hUone)
        hidU_pullback
    exact h1.symm.trans h2
  have hover : q ≫ U.ι ≫ G.hom = Spec.map (dInl R) := by
    have hfbase : f.left ≫ H.hom = G.hom := Over.w f
    calc
      q ≫ U.ι ≫ G.hom = (q ≫ U.ι ≫ f.left) ≫ H.hom := by
        rw [← Category.assoc, ← hfbase]
        exact (Category.assoc (q ≫ U.ι) f.left H.hom).symm
      _ = v.hom.left ≫ H.hom := by rw [hqf]
      _ = Spec.map (dInl R) := Over.w v.hom
  let wOver : dPt R ⟶ G.overObj := Over.homMk (q ≫ U.ι) hover
  have hwTangent : IsTangentVector wOver := by
    apply Over.OverMorphism.ext
    change Spec.map (dFst R) ≫ q ≫ U.ι = G.one
    rw [← Category.assoc, hq0,
      AffineIdentityChart.identityLift_comp_ι]
  let w : LieTangent R G := LieTangent.mk wOver hwTangent
    (isInfinitesimallyAdditive_of_isLocalRing hwTangent)
  refine ⟨w, ?_⟩
  apply LieTangent.ext
  apply Over.OverMorphism.ext
  exact hqf

/-- **Additivity of the intrinsic-to-coordinate comparison.**

The two-axis point `tangentPair v w` restricts to `v` and `w` on the axes and
to `v + w` along `ε₁ = ε₂ = ε`.  On dual-number rings, the last restriction
adds the two infinitesimal components. -/
@[simp] theorem lieTangentToCoordinateRing_add (v w : LieTangent R G) :
    lieTangentToCoordinateRing (v + w) =
      lieTangentToCoordinateRing v + lieTangentToCoordinateRing w := by
  apply LinearMap.ext
  intro m
  obtain ⟨x, rfl⟩ :=
    (AffineCoords.coordAug R G).augIdeal.toCotangent_surjective m
  rw [lieTangentToCoordinateRing_toCotangent]
  simp only [LinearMap.add_apply]
  rw [lieTangentToCoordinateRing_toCotangent,
    lieTangentToCoordinateRing_toCotangent]
  change TrivSqZeroExt.snd (tangentPullback (v + w).hom x.1) =
    TrivSqZeroExt.snd (tangentPullback v.hom x.1) +
      TrivSqZeroExt.snd (tangentPullback w.hom x.1)
  have hsum : tangentPullback (v + w).hom =
      tangentPullback2 (tangentPair v w) ≫
        dmap21 R (lComb R 1 1) := by
    rw [← tComb_tangentPair_add v w, tangentPullback_tComb]
  have hleft : tangentPullback v.hom =
      tangentPullback2 (tangentPair v w) ≫
        dmap21 R (lComb R 1 0) := by
    rw [← tComb_tangentPair_left v w, tangentPullback_tComb]
  have hright : tangentPullback w.hom =
      tangentPullback2 (tangentPair v w) ≫
        dmap21 R (lComb R 0 1) := by
    rw [← tComb_tangentPair_right v w, tangentPullback_tComb]
  rw [hsum, hleft, hright]
  simp [dmap21, lComb]

/-! ## 4. Constructing the inverse on affine schemes -/

/-- A coordinate-ring tangent functional gives a morphism from the dual-number
scheme to an affine group scheme.  The construction is the contravariant
`Spec` of `AugmentedAlgebra.tangentAlgHom`, transported back across the
affine `Γ-Spec` comparison. -/
def affineTangentLeft [IsAffine G.carrier]
    (ell : lieOfAffine R G) : Spec (dnum R) ⟶ G.carrier :=
  Spec.map (CommRingCat.ofHom
      ((AffineCoords.coordAug R G).tangentAlgHom ell).toRingHom) ≫
    inv G.carrier.toSpecΓ

@[simp] theorem affineTangentLeft_comp_toSpecΓ [IsAffine G.carrier]
    (ell : lieOfAffine R G) :
    affineTangentLeft ell ≫ G.carrier.toSpecΓ =
      Spec.map (CommRingCat.ofHom
        ((AffineCoords.coordAug R G).tangentAlgHom ell).toRingHom) := by
  simp [affineTangentLeft]

/-- The affine morphism constructed from a cotangent functional respects the
structure maps to `Spec R`. -/
theorem affineTangentLeft_over [IsAffine G.carrier]
    (ell : lieOfAffine R G) :
    affineTangentLeft ell ≫ G.hom = Spec.map (dInl R) := by
  rw [← cancel_mono (Spec R).toSpecΓ]
  rw [Category.assoc, Scheme.toSpecΓ_naturality]
  rw [← Category.assoc, affineTangentLeft_comp_toSpecΓ]
  rw [← Spec.map_comp]
  rw [Scheme.toSpecΓ_naturality]
  rw [show (Spec (dnum R)).toSpecΓ =
      Spec.map (Scheme.ΓSpecIso (dnum R)).hom from
    Scheme.isoSpec_Spec_hom (dnum R)]
  rw [← Spec.map_comp]
  rw [Spec.map_inj]
  rw [Scheme.ΓSpecIso_naturality]
  rw [← cancel_epi (Scheme.ΓSpecIso R).inv]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  have hSimpa := ((AffineCoords.coordAug R G).tangentAlgHom ell).commutes r
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
      CommRingCat.comp_apply, CommRingCat.coe_of,
      AffineCoords.coordAug, AffineCoords.coordAlgebra, dInl] at hSimpa ⊢
  exact hSimpa

/-- The dual-number morphism, now regarded as a morphism over `Spec R`. -/
def affineTangentOver [IsAffine G.carrier]
    (ell : lieOfAffine R G) : dPt R ⟶ G.overObj :=
  Over.homMk (affineTangentLeft ell) (affineTangentLeft_over ell)

@[simp] theorem affineTangentOver_left [IsAffine G.carrier]
    (ell : lieOfAffine R G) :
    (affineTangentOver ell).left = affineTangentLeft ell := rfl

/-- Pulling global sections back along the constructed affine morphism gives
exactly the dual-number algebra map from which it was built. -/
theorem tangentPullback_affineTangentOver [IsAffine G.carrier]
    (ell : lieOfAffine R G) :
    tangentPullback (affineTangentOver ell) =
      CommRingCat.ofHom
        ((AffineCoords.coordAug R G).tangentAlgHom ell).toRingHom := by
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(G.carrier, ⊤)).hom]
  rw [tangentPullback]
  change (Scheme.ΓSpecIso Γ(G.carrier, ⊤)).hom ≫
      (affineTangentLeft ell).appTop ≫ (Scheme.ΓSpecIso (dnum R)).hom = _
  rw [← Scheme.toSpecΓ_appTop]
  conv_lhs =>
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop,
      affineTangentLeft_comp_toSpecΓ]
  rw [Scheme.ΓSpecIso_naturality]
  simp only [Scheme.toSpecΓ_appTop, AffineCoords.coordAug]
  all_goals try rfl

/-- The constructed affine morphism is based at the identity: reducing the
dual number to zero gives the unit section. -/
theorem isTangentVector_affineTangentOver [IsAffine G.carrier]
    (ell : lieOfAffine R G) :
    IsTangentVector (affineTangentOver ell) := by
  letI : IsAffine G.overObj.left :=
    inferInstanceAs (IsAffine G.carrier)
  apply Over.OverMorphism.ext
  apply AlgebraicGeometry.ext_of_isAffine
  change (Spec.map (dFst R) ≫ affineTangentLeft ell).appTop =
    G.one.appTop
  rw [Scheme.Hom.comp_appTop]
  rw [← cancel_mono (Scheme.ΓSpecIso R).hom]
  rw [Category.assoc, Scheme.ΓSpecIso_naturality]
  rw [← Category.assoc]
  change tangentPullback (affineTangentOver ell) ≫ dFst R =
    G.one.appTop ≫ (Scheme.ΓSpecIso R).hom
  rw [tangentPullback_affineTangentOver]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change TrivSqZeroExt.fst
      ((AffineCoords.coordAug R G).tangentAlgHom ell a) =
    (AffineCoords.coordAug R G).aug a
  exact AugmentedAlgebra.tangentAlgHom_fst
    (AffineCoords.coordAug R G) ell a

/-- Once infinitesimal additivity is known, the affine dual-number point is an
intrinsic Lie tangent vector. -/
def affineTangent [IsAffine G.carrier] (ell : lieOfAffine R G)
    (hadd : IsInfinitesimallyAdditive (affineTangentOver ell)) :
    LieTangent R G :=
  LieTangent.mk (affineTangentOver ell)
    (isTangentVector_affineTangentOver ell) hadd

/-- The intrinsic-to-coordinate comparison sends the constructed affine
tangent vector back to its original cotangent functional.  Thus the only
remaining ingredient for surjectivity is infinitesimal additivity, i.e. the
affine group-law/Hopf compatibility. -/
theorem lieTangentToCoordinateRing_affineTangent [IsAffine G.carrier]
    (ell : lieOfAffine R G)
    (hadd : IsInfinitesimallyAdditive (affineTangentOver ell)) :
    lieTangentToCoordinateRing (affineTangent ell hadd) = ell := by
  apply LinearMap.ext
  intro m
  obtain ⟨x, rfl⟩ :=
    (AffineCoords.coordAug R G).augIdeal.toCotangent_surjective m
  rw [lieTangentToCoordinateRing_toCotangent]
  change TrivSqZeroExt.snd
      (tangentPullback (affineTangentOver ell) x.1) = _
  rw [tangentPullback_affineTangentOver]
  exact AugmentedAlgebra.tangentAlgHom_snd_of_augIdeal
    (AffineCoords.coordAug R G) ell x

/-- Conditional surjectivity, with the exact remaining group-theoretic
premise exposed. -/
theorem lieTangentToCoordinateRing_surjective_of_affineTangent_additive
    [IsAffine G.carrier]
    (hadd : ∀ ell : lieOfAffine R G,
      IsInfinitesimallyAdditive (affineTangentOver ell)) :
    Function.Surjective (lieTangentToCoordinateRing (R := R) (G := G)) := by
  intro ell
  exact ⟨affineTangent ell (hadd ell),
    lieTangentToCoordinateRing_affineTangent ell (hadd ell)⟩

/-- For an affine group scheme, the comparison map is surjective.  The
constructed inverse point is automatically infinitesimally additive by the
two-axis theorem. -/
theorem lieTangentToCoordinateRing_surjective [IsAffine G.carrier] :
    Function.Surjective
      (lieTangentToCoordinateRing (R := R) (G := G)) :=
  lieTangentToCoordinateRing_surjective_of_affineTangent_additive fun ell =>
    isInfinitesimallyAdditive_of_isAffine
      (isTangentVector_affineTangentOver ell)

/-- The intrinsic-to-coordinate comparison as an actual linear map. -/
def lieTangentToCoordinateRingLinear [IsAffine G.carrier] :
    LieTangent R G →ₗ[R] lieOfAffine R G where
  toFun := lieTangentToCoordinateRing
  map_add' := lieTangentToCoordinateRing_add
  map_smul' := by intros; simp

/-! ## 5. The affine comparison theorem -/

/-- The proposition shape historically used by production consumers for the
affine comparison theorem: for an affine group scheme over an affine base the
intrinsic tangent Lie algebra and the coordinate-ring Lie algebra
`ω(G)^∨ = (I/I²)^∨` agree through the comparison map of §3. -/
def LieTangentAffineComparisonStatement (R : CommRingCat.{u})
    (G : CommGroupSchemeOver (Spec R)) [IsAffine G.carrier] : Prop :=
  ∃ e : LieTangent R G ≃ₗ[R] lieOfAffine R G,
    ∀ v : LieTangent R G, e v = lieTangentToCoordinateRing v

/-- **The affine intrinsic/coordinate Lie comparison.** -/
def lieTangentAffineComparison [IsAffine G.carrier] :
    LieTangent R G ≃ₗ[R] lieOfAffine R G :=
  LinearEquiv.ofBijective
    (lieTangentToCoordinateRingLinear (G := G))
    ⟨lieTangentToCoordinateRing_injective,
      lieTangentToCoordinateRing_surjective⟩

@[simp] theorem lieTangentAffineComparison_apply [IsAffine G.carrier]
    (v : LieTangent R G) :
    lieTangentAffineComparison v = lieTangentToCoordinateRing v := by
  change lieTangentToCoordinateRingLinear v = _
  rfl

/-- The formerly isolated affine comparison statement is now a theorem. -/
theorem lieTangentAffineComparisonStatement [IsAffine G.carrier] :
    LieTangentAffineComparisonStatement R G :=
  ⟨lieTangentAffineComparison, lieTangentAffineComparison_apply⟩

/-- The coordinate augmented algebra of an affine smooth group scheme is a
smooth algebra over the affine base. -/
theorem coordAug_smooth_of_affine
    (G : CommGroupSchemeOver (Spec R)) [IsAffine G.carrier] [Smooth G.hom] :
    Algebra.Smooth R (AffineCoords.coordAug R G).carrier := by
  have htop : RingHom.Smooth G.hom.appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp inferInstance
  rw [← RingHom.smooth_algebraMap]
  change RingHom.Smooth
    (((Scheme.ΓSpecIso R).inv ≫ G.hom.appTop).hom)
  exact RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)) htop

/-- For an affine smooth group scheme, the intrinsic tangent Lie algebra is
finite.  All cotangent finiteness is proved internally by
`AugmentedAlgebra.lieAlg_finite_of_smooth`. -/
theorem lieTangent_finite_of_affine_smooth
    (G : CommGroupSchemeOver (Spec R)) [IsAffine G.carrier] [Smooth G.hom] :
    Module.Finite R (LieTangent R G) := by
  letI : Algebra.Smooth R (AffineCoords.coordAug R G).carrier :=
    coordAug_smooth_of_affine G
  letI : Module.Finite R (lieOfAffine R G) :=
    AugmentedAlgebra.lieAlg_finite_of_smooth (AffineCoords.coordAug R G)
  exact Module.Finite.equiv
    (lieTangentAffineComparison (R := R) (G := G)).symm

/-- For an affine smooth group scheme, the intrinsic tangent Lie algebra is
projective. -/
theorem lieTangent_projective_of_affine_smooth
    (G : CommGroupSchemeOver (Spec R)) [IsAffine G.carrier] [Smooth G.hom] :
    Module.Projective R (LieTangent R G) := by
  letI : Algebra.Smooth R (AffineCoords.coordAug R G).carrier :=
    coordAug_smooth_of_affine G
  letI : Module.Projective R (lieOfAffine R G) :=
    AugmentedAlgebra.lieAlg_projective_of_smooth (AffineCoords.coordAug R G)
  exact Module.Projective.of_equiv
    (lieTangentAffineComparison (R := R) (G := G)).symm

end Lie
end Va3
