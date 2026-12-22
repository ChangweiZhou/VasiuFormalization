import RequestProject.Crystalline.LieTangent
import RequestProject.Crystalline.VectorGroupPredicate

/-!
# `Lie(V(R^n)) = R^n`: the non-vacuity test for the intrinsic tangent Lie algebra

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: the crystal attached to an abelian
  scheme is the dual of the Lie algebra of the universal vector extension.
  Messing's universal vector extension is an extension of the abelian scheme by
  a **vector group**, so the Lie algebra of a vector group is the piece of the
  source construction that must come out right.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I: `Lie(V(M)) = M`; in particular `Lie(𝔾ₐ) = O_S`.

## What this file does (round M-CRYS 5D, §9)

It computes the intrinsic tangent Lie algebra of
`RequestProject/Crystalline/VectorGroupScheme.lean`'s actual vector group
`V(R^n) = 𝔸(n; Spec R)`:

```text
Va3.Lie.LieTangent R (VectorGroup.affineSpaceGroup n (Spec R))  ≃ₗ[R]  (n → R)
```

and specialises it to `𝔾ₐ`:

```text
Va3.Lie.LieTangent R (VectorGroup.Ga (Spec R))  ≃ₗ[R]  R.
```

This is the principal non-vacuity check of the new `Lie`: it shows that
`LieTangent` is *not* the zero module, that its `R`-module structure (built in
`RequestProject/Crystalline/LieTangent.lean` from the dual-number scalings
`ε ↦ r ε`) is the expected one, and that the additive structure inherited from
the group law of `G` is the expected one.

It also discharges, for vector groups, the infinitesimal-additivity condition
that `LieTangent.lean` carries as a hypothesis on elements: here it is an
actual theorem, `Va3.Lie.isInfinitesimallyAdditive_tvOver`, proved by an actual
computation with dual numbers.

## Main declarations

* `Va3.Lie.vecGroup` — abbreviation for `V(R^n) = 𝔸(n; Spec R)` as a
  commutative group scheme over `Spec R`.
* `Va3.Lie.coordOf` — the dual-number coordinates of a tangent vector.
* `Va3.Lie.tvOver` — the tangent vector with prescribed coordinates
  `ε ↦ (c i · ε)ᵢ`, together with `Va3.Lie.isTangentVector_tvOver` and
  `Va3.Lie.isInfinitesimallyAdditive_tvOver`.
* `Va3.Lie.lieTangentVecGroupEquiv` — `Lie(V(R^n)) ≃ₗ[R] R^n`.
* `Va3.Lie.lieTangentGaEquiv` — `Lie(𝔾ₐ) ≃ₗ[R] R`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open AffineSpace
open VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Lie

variable {R : CommRingCat.{u}} {n : Type u}

/-! ## 0. Elementary transport lemmas

Small bookkeeping lemmas moving elements across `Γ(Spec A, ⊤) ≅ A` and along
composites of scheme morphisms. -/

/-- Global sections of a composite, in element form. -/
lemma appTop_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- Naturality of `Γ(Spec -, ⊤) ≅ -` in element form: taking global sections of
`Spec φ` is `φ` under the identification `Γ(Spec A, ⊤) ≅ A`. -/
lemma gammaSpec_hom_appTop {A B : CommRingCat.{u}} (phi : A ⟶ B) (x : Γ(Spec A, ⊤)) :
    (Scheme.ΓSpecIso B).hom ((Spec.map phi).appTop x)
      = phi ((Scheme.ΓSpecIso A).hom x) := by
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]

/-- The `inv`-direction of `gammaSpec_hom_appTop`. -/
lemma gammaSpec_inv_appTop {A B : CommRingCat.{u}} (phi : A ⟶ B) (x : A) :
    (Spec.map phi).appTop ((Scheme.ΓSpecIso A).inv x)
      = (Scheme.ΓSpecIso B).inv (phi x) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

@[simp] lemma gammaSpec_hom_inv (A : CommRingCat.{u}) (x : A) :
    (Scheme.ΓSpecIso A).hom ((Scheme.ΓSpecIso A).inv x) = x := by
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl

@[simp] lemma gammaSpec_inv_hom (A : CommRingCat.{u}) (x : Γ(Spec A, ⊤)) :
    (Scheme.ΓSpecIso A).inv ((Scheme.ΓSpecIso A).hom x) = x := by
  rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl

lemma gammaSpec_inv_add (A : CommRingCat.{u}) (x y : A) :
    (Scheme.ΓSpecIso A).inv (x + y)
      = (Scheme.ΓSpecIso A).inv x + (Scheme.ΓSpecIso A).inv y :=
  RingHom.map_add _ _ _

lemma gammaSpec_hom_add (A : CommRingCat.{u}) (x y : Γ(Spec A, ⊤)) :
    (Scheme.ΓSpecIso A).hom (x + y)
      = (Scheme.ΓSpecIso A).hom x + (Scheme.ΓSpecIso A).hom y :=
  RingHom.map_add _ _ _

@[simp] lemma dFst_apply (x : TrivSqZeroExt R R) : dFst R x = TrivSqZeroExt.fst x := rfl

@[simp] lemma dmap11_apply (f : R →ₗ[R] R) (x : TrivSqZeroExt R R) :
    dmap11 R f x = TrivSqZeroExt.map f x := rfl

@[simp] lemma dmap12_apply (f : R →ₗ[R] (R × R)) (x : TrivSqZeroExt R R) :
    dmap12 R f x = TrivSqZeroExt.map f x := rfl

/-! ## 1. The vector group and the structural formulas for its hom-groups -/

/-- **The vector group `V(R^n) = 𝔸(n; Spec R)`** as a commutative group scheme
over `Spec R` (Messing, LNM 264, Ch. I: the group `V(M)` for `M = R^n`). -/
abbrev vecGroup (R : CommRingCat.{u}) (n : Type u) : CommGroupSchemeOver (Spec R) :=
  VectorGroup.affineSpaceGroup n (Spec R)

/-- The unit of the hom-group `Hom_{Over S}(T, G)` is the composite of the
structure morphism of `T` with the identity section of `G`. -/
lemma one_left {S : Scheme.{u}} {T : Over S} {G : CommGroupSchemeOver S} :
    (1 : T ⟶ G.overObj).left = T.hom ≫ G.one := rfl

/-- The multiplication of the hom-group `Hom_{Over S}(T, G)` is the group law
of `G` applied to the fibre-product lift of the two morphisms. -/
lemma mul_left {S : Scheme.{u}} {T : Over S} {G : CommGroupSchemeOver S}
    (f g : T ⟶ G.overObj) :
    (f * g).left = pullback.lift f.left g.left (f.w.trans g.w.symm) ≫ G.mul := rfl

/-! ## 2. The coordinates of an `R[ε]`-point of the vector group -/

/-- **The dual-number coordinates of a morphism `Spec R[ε] ⟶ 𝔸(n; Spec R)`**:
the `i`-th coordinate function of affine space evaluated on the morphism and
read in `R[ε]` through `Γ(Spec R[ε], ⊤) ≅ R[ε]`. -/
def coordAt (f : Spec (dnum R) ⟶ 𝔸(n; Spec R)) (i : n) : TrivSqZeroExt R R :=
  (Scheme.ΓSpecIso (dnum R)).hom (f.appTop (coord (Spec R) i))

/-- **The dual-number coordinates of an `R[ε]`-point of `V(R^n)` over
`Spec R`.** -/
def coordOf (v : dPt R ⟶ (vecGroup R n).overObj) (i : n) : TrivSqZeroExt R R :=
  coordAt v.left i

/-- **A tangent vector of `V(R^n)` has purely infinitesimal coordinates.**  The
constant term of the `i`-th coordinate of an `R[ε]`-point reducing to the zero
section is `0`. -/
lemma fst_coordOf {v : dPt R ⟶ (vecGroup R n).overObj} (hv : IsTangentVector v) (i : n) :
    TrivSqZeroExt.fst (coordOf v i) = 0 := by
  have h : Spec.map (dFst R) ≫ v.left = 𝟙 (Spec R) ≫ VectorGroup.zero n (Spec R) := by
    have := congrArg CommaMorphism.left hv
    simpa [one_left] using! this
  have h2 := congrArg
    (fun f : Spec R ⟶ 𝔸(n; Spec R) => (Scheme.ΓSpecIso R).hom (f.appTop (coord (Spec R) i))) h
  simp only [Category.id_comp, appTop_comp_apply, gammaSpec_hom_appTop] at h2
  have hz : (VectorGroup.zero n (Spec R)).appTop (coord (Spec R) i) = 0 := by
    simp [VectorGroup.zero]
  rw [hz, RingHom.map_zero] at h2
  exact h2

/-! ## 3. The tangent vector with prescribed coordinates -/

/-- The underlying morphism `Spec R[ε] ⟶ 𝔸(n; Spec R)` of the tangent vector
with coordinates `ε ↦ c i · ε`. -/
def tvLeft (R : CommRingCat.{u}) (c : n → R) : Spec (dnum R) ⟶ 𝔸(n; Spec R) :=
  homOfVector (Spec.map (dInl R))
    (fun i => (Scheme.ΓSpecIso (dnum R)).inv (TrivSqZeroExt.inr (c i)))

@[simp] lemma tvLeft_over (c : n → R) :
    tvLeft R c ≫ VectorGroup.proj n (Spec R) = Spec.map (dInl R) :=
  homOfVector_over _ _

@[simp] lemma tvLeft_appTop_coord (c : n → R) (i : n) :
    (tvLeft R c).appTop (coord (Spec R) i)
      = (Scheme.ΓSpecIso (dnum R)).inv (TrivSqZeroExt.inr (c i)) :=
  homOfVector_appTop_coord _ _ i

@[simp] lemma coordAt_tvLeft (c : n → R) (i : n) :
    coordAt (tvLeft R c) i = TrivSqZeroExt.inr (c i) := by
  simp [coordAt]

/-- **The tangent vector of `V(R^n)` with coordinate vector `c`**: the
`R[ε]`-point `ε ↦ (c i · ε)ᵢ` of the affine space, as an actual morphism
`Spec R[ε] ⟶ V(R^n)` over `Spec R`. -/
def tvOver (R : CommRingCat.{u}) (c : n → R) : dPt R ⟶ (vecGroup R n).overObj :=
  Over.homMk (tvLeft R c) (tvLeft_over c)

@[simp] lemma coordOf_tvOver (c : n → R) (i : n) :
    coordOf (tvOver R c) i = TrivSqZeroExt.inr (c i) :=
  coordAt_tvLeft c i

/-- `tvOver R c` reduces to the identity (zero) section along `ε ↦ 0`: it is an
actual tangent vector at the identity. -/
theorem isTangentVector_tvOver (c : n → R) : IsTangentVector (tvOver R c) := by
  apply Over.OverMorphism.ext
  show Spec.map (dFst R) ≫ tvLeft R c = 𝟙 (Spec R) ≫ VectorGroup.zero n (Spec R)
  rw [Category.id_comp]
  refine hom_ext ?_ ?_
  · rw [Category.assoc]
    show _ ≫ tvLeft R c ≫ VectorGroup.proj n (Spec R) = _
    rw [tvLeft_over, ← Spec.map_comp, dInl_dFst, Spec.map_id]
    exact VectorGroup.zero_proj.symm
  · intro i
    rw [appTop_comp_apply, tvLeft_appTop_coord, gammaSpec_inv_appTop, dFst_apply,
      TrivSqZeroExt.fst_inr, RingHom.map_zero]
    symm
    simp [VectorGroup.zero]

/-- **Infinitesimal additivity is an actual theorem for vector groups.**

`v(ε₁ + ε₂) = v(ε₁) + v(ε₂)` holds for the tangent vector with coordinates
`c`, because on coordinates it is the identity
`inr (c i, c i) = inr (c i, 0) + inr (0, c i)` in `R[ε₁, ε₂]`.  This is exactly
the computation that the general definition in
`RequestProject/Crystalline/LieTangent.lean` has to carry as a condition on
elements for a general group scheme. -/
theorem isInfinitesimallyAdditive_tvOver (c : n → R) :
    IsInfinitesimallyAdditive (tvOver R c) := by
  have hpb : (Spec.map (dmap12 R (LinearMap.inl R R R)) ≫ tvLeft R c)
        ≫ VectorGroup.proj n (Spec R)
      = (Spec.map (dmap12 R (LinearMap.inr R R R)) ≫ tvLeft R c)
        ≫ VectorGroup.proj n (Spec R) := by
    rw [Category.assoc, Category.assoc, tvLeft_over, ← Spec.map_comp, ← Spec.map_comp,
      dInl_dmap12, dInl_dmap12]
  apply Over.OverMorphism.ext
  show Spec.map (dmap12 R (lDiag R)) ≫ tvLeft R c
      = pullback.lift (Spec.map (dmap12 R (LinearMap.inl R R R)) ≫ tvLeft R c)
          (Spec.map (dmap12 R (LinearMap.inr R R R)) ≫ tvLeft R c) hpb
        ≫ VectorGroup.add n (Spec R)
  refine hom_ext ?_ ?_
  · rw [Category.assoc]
    show _ ≫ tvLeft R c ≫ VectorGroup.proj n (Spec R) = _
    rw [tvLeft_over, ← Spec.map_comp, dInl_dmap12, Category.assoc, VectorGroup.add_proj,
      ← Category.assoc, pullback.lift_fst, Category.assoc, tvLeft_over, ← Spec.map_comp,
      dInl_dmap12]
  · intro i
    rw [VectorGroup.appTop_comp_add, pullback.lift_fst, pullback.lift_snd]
    simp only [appTop_comp_apply, tvLeft_appTop_coord]
    rw [gammaSpec_inv_appTop, gammaSpec_inv_appTop, gammaSpec_inv_appTop,
      ← gammaSpec_inv_add, dmap12_apply, dmap12_apply, dmap12_apply]
    refine congrArg _ ?_
    simp [lDiag, TrivSqZeroExt.ext_iff]

/-- Every tangent vector of `V(R^n)` is the tangent vector attached to its own
coordinate vector: the coordinates determine the tangent vector. -/
theorem eq_tvOver {v : dPt R ⟶ (vecGroup R n).overObj} (hv : IsTangentVector v) :
    v = tvOver R (fun i => TrivSqZeroExt.snd (coordOf v i)) := by
  apply Over.OverMorphism.ext
  refine hom_ext ?_ ?_
  · show v.left ≫ VectorGroup.proj n (Spec R)
        = tvLeft R (fun i => TrivSqZeroExt.snd (coordOf v i)) ≫ VectorGroup.proj n (Spec R)
    rw [tvLeft_over]
    exact Over.w v
  · intro i
    refine Eq.trans ?_
      (tvLeft_appTop_coord (fun i => TrivSqZeroExt.snd (coordOf v i)) i).symm
    refine Eq.trans (gammaSpec_inv_hom (dnum R) _).symm (congrArg _ ?_)
    show coordOf v i = TrivSqZeroExt.inr (TrivSqZeroExt.snd (coordOf v i))
    ext
    · simpa using! fst_coordOf hv i
    · simp

/-! ## 4. The coordinates are additive and `R`-linear -/

/-- The affine coordinates of the sum of two `R[ε]`-points are the sums of
their coordinates. -/
lemma coordAt_lift_add (a b : Spec (dnum R) ⟶ 𝔸(n; Spec R))
    (h : a ≫ VectorGroup.proj n (Spec R) = b ≫ VectorGroup.proj n (Spec R)) (i : n) :
    coordAt (pullback.lift a b h ≫ VectorGroup.add n (Spec R)) i
      = coordAt a i + coordAt b i := by
  simp only [coordAt]
  rw [VectorGroup.appTop_comp_add, pullback.lift_fst, pullback.lift_snd, gammaSpec_hom_add]

/-- The group law of `V(R^n)` adds coordinates. -/
lemma coordOf_mul (v w : dPt R ⟶ (vecGroup R n).overObj) (i : n) :
    coordOf (v * w) i = coordOf v i + coordOf w i :=
  coordAt_lift_add v.left w.left (v.w.trans w.w.symm) i

/-- The dual-number scaling `ε ↦ r ε` multiplies coordinates by `r`. -/
lemma coordOf_tScale (r : R) (v : dPt R ⟶ (vecGroup R n).overObj) (i : n) :
    coordOf (tScale R r ≫ v) i = TrivSqZeroExt.map (lScale R r) (coordOf v i) := by
  show coordAt (Spec.map (dmap11 R (lScale R r)) ≫ v.left) i = _
  simp only [coordAt]
  rw [appTop_comp_apply, gammaSpec_hom_appTop, dmap11_apply]
  rfl

/-! ## 5. `Lie(V(R^n)) ≃ₗ[R] R^n` -/

/-- **The Lie algebra of the vector group is its module of coordinates**
(Messing, LNM 264, Ch. I: `Lie(V(M)) = M`).

An actual `R`-linear isomorphism

```text
Lie(V(R^n))  ≃ₗ[R]  R^n,
```

between the intrinsically defined tangent Lie algebra of
`RequestProject/Crystalline/LieTangent.lean` — built with no affineness
hypothesis, from actual dual-number morphisms of schemes — and the free module
`R^n`.  It sends a tangent vector to the infinitesimal parts of its affine
coordinates.  This is the principal non-vacuity test of the construction:
`LieTangent` is not the zero module, its addition is the one induced by the
group law and its `R`-action is the one induced by `ε ↦ r ε`. -/
def lieTangentVecGroupEquiv (R : CommRingCat.{u}) (n : Type u) :
    LieTangent R (vecGroup R n) ≃ₗ[R] (n → R) where
  toFun v i := TrivSqZeroExt.snd (coordOf v.hom i)
  map_add' v w := by
    funext i
    show TrivSqZeroExt.snd (coordOf (v.hom * w.hom) i) = _
    rw [coordOf_mul]
    rfl
  map_smul' r v := by
    funext i
    show TrivSqZeroExt.snd (coordOf (tScale R r ≫ v.hom) i) = _
    rw [coordOf_tScale]
    simp [lScale]
  invFun c := LieTangent.mk (tvOver R c) (isTangentVector_tvOver c)
    (isInfinitesimallyAdditive_tvOver c)
  left_inv v := by
    refine LieTangent.ext ?_
    rw [LieTangent.hom_mk]
    exact (eq_tvOver v.isTangentVector).symm
  right_inv c := by
    funext i
    show TrivSqZeroExt.snd (coordOf (tvOver R c) i) = c i
    rw [coordOf_tvOver]
    simp

@[simp] lemma lieTangentVecGroupEquiv_apply (v : LieTangent R (vecGroup R n)) (i : n) :
    lieTangentVecGroupEquiv R n v i = TrivSqZeroExt.snd (coordOf v.hom i) := rfl

/-- **`Lie(𝔾ₐ) ≃ₗ[R] R`.**

The special case `n = 1` of `lieTangentVecGroupEquiv`: the Lie algebra of the
additive group `𝔾ₐ = V(O_{Spec R})` over `Spec R` is free of rank one.  This is
the smallest non-vacuity statement for the intrinsic `Lie` of round
M-CRYS 5D. -/
def lieTangentGaEquiv (R : CommRingCat.{u}) :
    LieTangent R (VectorGroup.affineSpaceGroup PUnit.{u + 1} (Spec R)) ≃ₗ[R] R :=
  (lieTangentVecGroupEquiv R PUnit.{u + 1}).trans (LinearEquiv.funUnique _ _ _)

/-! ## 6. Finite projectivity for an intrinsic vector-group kernel -/

/-- The tangent Lie algebra of an intrinsic finite-rank vector group over an
affine base is finite.  This is the endpoint theorem needed in Messing's Lie
sequence: it transports the explicit computation `Lie(V(R^n)) = R^n` across
the group-scheme isomorphism carried by `IsVectorGroup`. -/
theorem lieTangent_finite_of_isVectorGroup
    (G : CommGroupSchemeOver (Spec R)) (hG : IsVectorGroup G) :
    Module.Finite R (LieTangent R G) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hG
  letI := hn
  let E : LieTangent R G ≃ₗ[R] (n → R) :=
    (lieTangentCongr e).trans (lieTangentVecGroupEquiv R n)
  exact Module.Finite.equiv E.symm

/-- The tangent Lie algebra of an intrinsic finite-rank vector group over an
affine base is projective. -/
theorem lieTangent_projective_of_isVectorGroup
    (G : CommGroupSchemeOver (Spec R)) (hG : IsVectorGroup G) :
    Module.Projective R (LieTangent R G) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hG
  letI := hn
  let E : LieTangent R G ≃ₗ[R] (n → R) :=
    (lieTangentCongr e).trans (lieTangentVecGroupEquiv R n)
  exact Module.Projective.of_equiv E.symm

end Lie
end Va3
