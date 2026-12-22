import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Tactic.NormNum
import RequestProject.Concrete.AffineGroupHopf

/-!
# The functor of points of a finite-type affine group

`RequestProject/Concrete/AffineGroupHopf.lean` represents an affine group scheme
of finite type over `k` by its coordinate Hopf algebra.  This file shows that
such an object really *is* a group-valued functor and not merely a packaged
coordinate algebra: for every commutative `k`-algebra `A` the set

```text
G.Points A := O(G) →ₐ[k] A
```

carries an actual `Group` structure, whose multiplication is convolution
against the comultiplication, whose unit comes from the counit and whose
inversion comes from the antipode.  The group axioms are **proved** from
coassociativity, the counit laws and the antipode axioms; they are not fields of
`AffineGroupHopf`.

## The distinction the blueprint keeps confusing

There are two different objects here, and they must not be identified:

* **the affine group `G`** — the object `G : AffineGroupHopf k`, i.e. the group
  scheme, equivalently its coordinate Hopf algebra;
* **the abstract group `G(A)`** — `G.Points A` for one fixed commutative
  `k`-algebra `A`, in particular `G.basePoints = G.Points k` and, over `ℚ`,
  `G.rationalPoints = G.Points ℚ`.

A homomorphism of the abstract groups `G(ℚ) → H(ℚ)` is *not* a morphism of
algebraic groups, and knowing `G(ℚ)` does not determine `G`.  The blueprint
layers currently carry only the abstract group; the affine group is the object
defined in `AffineGroupHopf`, and its points are *derived* here, never chosen
independently.

## Contents

* `VasiuICM.AffineGroupPoints.antipodeAlgHom` — for a *commutative* Hopf
  algebra the antipode is an algebra homomorphism.  Mathlib (pinned) proves
  `antipode_one` only; anti-multiplicativity is proved here by the classical
  convolution argument, and it is what makes inversion of points well defined.
* `VasiuICM.AffineGroupHopf.Points` and its `Group` instance.
* `Points.mapAlg` — naturality in the algebra, with the two functor laws.
* `Hom.pointsMap` — the map of point groups induced by a morphism of affine
  groups, contravariant on coordinate algebras, covariant on points.
* `basePoints`, `rationalPoints`.
* A genuinely nontrivial example: `𝔾ₘ(ℚ)` contains an element `≠ 1`.
-/

namespace VasiuICM

universe u v w w₂ w₃

open TensorProduct WithConv

namespace AffineGroupPoints

/-! ## The antipode of a commutative Hopf algebra is an algebra map -/

variable {k : Type u} [CommRing k]

section Antipode

variable {A : Type v} [CommRing A] [HopfAlgebra k A]

/-- Multiplication `A ⊗[k] A → A` of a commutative bialgebra, as a coalgebra
homomorphism.  This is the bialgebra axiom `comul (a * b) = comul a * comul b`
(and its counit analogue) in bundled form; the pinned Mathlib does not bundle
it. -/
noncomputable def mulCoalgHom (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [HopfAlgebra k A] : (A ⊗[k] A) →ₗc[k] A where
  toLinearMap := (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap
  counit_comp := by
    ext x y
    simp [Bialgebra.counit_mul, mul_comm]
  map_comp_comul := by
    ext x y
    show (map (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap
        (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap)
        (Coalgebra.comul (R := k) (x ⊗ₜ[k] y)) = Coalgebra.comul (R := k) (x * y)
    rw [Bialgebra.comul_mul]
    show (map (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap
        (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap)
        ((AlgebraTensorModule.tensorTensorTensorComm k k k k A A A A)
          (Coalgebra.comul (R := k) x ⊗ₜ[k] Coalgebra.comul (R := k) y)) =
        Coalgebra.comul (R := k) x * Coalgebra.comul (R := k) y
    hopf_tensor_induction Coalgebra.comul (R := k) x with x₁ x₂
    hopf_tensor_induction Coalgebra.comul (R := k) y with y₁ y₂
    simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- **The antipode of a commutative Hopf algebra is multiplicative.**

The pinned Mathlib proves `HopfAlgebra.antipode_one` but not this; it is proved
here by the classical argument in the convolution monoid of `k`-linear maps
`A ⊗ A → A`: `S ∘ m` is a left convolution inverse of `m` (because `m` is a
coalgebra map, `mulCoalgHom`), and `m ∘ (S ⊗ S)` is a right convolution inverse
of `m` (because `m` is an algebra map and `S ⊗ S` is the antipode of
`A ⊗ A`), so the two agree. -/
theorem antipode_mul (a b : A) :
    HopfAlgebra.antipode k (a * b)
      = HopfAlgebra.antipode k a * HopfAlgebra.antipode k b := by
  have key : (toConv ((HopfAlgebra.antipode k (A := A)) ∘ₗ
        (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap) :
        WithConv ((A ⊗[k] A) →ₗ[k] A))
      = toConv ((Algebra.TensorProduct.lmul' k (S := A)).toLinearMap ∘ₗ
        AlgebraTensorModule.map (HopfAlgebra.antipode k (A := A))
          (HopfAlgebra.antipode k (A := A))) := by
    set F : WithConv ((A ⊗[k] A) →ₗ[k] A) :=
      toConv ((HopfAlgebra.antipode k (A := A)) ∘ₗ
        (Algebra.TensorProduct.lmul' k (S := A)).toLinearMap) with hF
    set m : WithConv ((A ⊗[k] A) →ₗ[k] A) :=
      toConv ((Algebra.TensorProduct.lmul' k (S := A)).toLinearMap) with hm
    set G : WithConv ((A ⊗[k] A) →ₗ[k] A) :=
      toConv ((Algebra.TensorProduct.lmul' k (S := A)).toLinearMap ∘ₗ
        AlgebraTensorModule.map (HopfAlgebra.antipode k (A := A))
          (HopfAlgebra.antipode k (A := A))) with hG
    have hFm : F * m = 1 := by
      have h := LinearMap.convMul_comp_coalgHom_distrib (R := k)
        (toConv (HopfAlgebra.antipode k (A := A)))
        (toConv (LinearMap.id (R := k) (M := A))) (mulCoalgHom k A)
      rw [convMul_antipode_id] at h
      apply toConv_injective.eq_iff.mpr
      refine LinearMap.ext fun z => ?_
      have h2 := LinearMap.congr_fun h z
      have hc := LinearMap.congr_fun (mulCoalgHom k A).counit_comp z
      simp only [hF, hm, LinearMap.convOne_def, LinearMap.comp_apply, LinearMap.convMul_apply,
        LinearMap.id_comp, Algebra.linearMap_apply] at h2 ⊢
      rw [← hc]
      exact h2.symm
    have hmG : m * G = 1 := by
      have h := LinearMap.algHom_comp_convMul_distrib (R := k)
        (Algebra.TensorProduct.lmul' k (S := A))
        (toConv (LinearMap.id (R := k) (M := A ⊗[k] A)))
        (toConv (HopfAlgebra.antipode k (A := A ⊗[k] A)))
      rw [convMul_id_antipode] at h
      apply toConv_injective.eq_iff.mpr
      refine LinearMap.ext fun z => ?_
      have h2 := LinearMap.congr_fun h z
      simp only [hG, hm, LinearMap.convOne_def, LinearMap.comp_apply, LinearMap.convMul_apply,
        LinearMap.comp_id, Algebra.linearMap_apply, AlgHom.toLinearMap_apply, AlgHom.commutes,
        TensorProduct.antipode_def] at h2 ⊢
      exact h2.symm
    calc F = F * (m * G) := by rw [hmG, mul_one]
      _ = (F * m) * G := (mul_assoc _ _ _).symm
      _ = G := by rw [hFm, one_mul]
  have := LinearMap.congr_fun (congrArg ofConv key) (a ⊗ₜ[k] b)
  simpa using! this

/-- **The antipode of a commutative Hopf algebra, as an algebra
homomorphism.**  This is inversion on the affine group `Spec A`. -/
noncomputable def antipodeAlgHom (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [HopfAlgebra k A] : A →ₐ[k] A :=
  AlgHom.ofLinearMap (HopfAlgebra.antipode k) HopfAlgebra.antipode_one
    (fun a b => antipode_mul a b)

@[simp]
theorem antipodeAlgHom_apply (a : A) :
    antipodeAlgHom k A a = HopfAlgebra.antipode k a := rfl

end Antipode

end AffineGroupPoints

namespace AffineGroupHopf

variable {k : Type u} [CommRing k]

/-- Convolution of an algebra homomorphism out of a Hopf algebra with the
antipode gives a left convolution inverse.  This is the fact that makes
inversion of points work. -/
theorem convMul_algHom_comp_antipode {C : Type v} {A : Type w} [CommRing C] [CommRing A]
    [HopfAlgebra k C] [Algebra k A] (f : C →ₐ[k] A) :
    (toConv ((f : C →ₗ[k] A) ∘ₗ HopfAlgebra.antipode k) * toConv (f : C →ₗ[k] A) :
      WithConv (C →ₗ[k] A)) = 1 := by
  have h := LinearMap.algHom_comp_convMul_distrib (R := k) f
    (toConv (HopfAlgebra.antipode k (A := C))) (toConv (LinearMap.id))
  rw [convMul_antipode_id] at h
  apply toConv_injective.eq_iff.mpr
  refine LinearMap.ext fun a => ?_
  have h2 := LinearMap.congr_fun h a
  simp only [LinearMap.convOne_def, LinearMap.comp_apply, LinearMap.convMul_apply,
    AlgHom.toLinearMap_apply, LinearMap.comp_id, Algebra.linearMap_apply,
    AlgHom.commutes] at h2 ⊢
  exact h2.symm

/-- **The `A`-points of the affine group `G`**: the `k`-algebra homomorphisms
from the coordinate algebra of `G` to `A`.

At this point this is only a *set*; the group structure is installed below,
after the group laws have been proved from the Hopf axioms. -/
def Points (G : AffineGroupHopf.{u, v} k) (A : Type w) [CommRing A] [Algebra k A] :
    Type max v w :=
  G.Coord →ₐ[k] A

namespace Points

variable {G : AffineGroupHopf.{u, v} k} {A : Type w} [CommRing A] [Algebra k A]

/-- A point, viewed as the algebra homomorphism it is. -/
def toAlgHom (f : G.Points A) : G.Coord →ₐ[k] A := f

/-- An algebra homomorphism `O(G) →ₐ[k] A`, viewed as an `A`-point of `G`. -/
def ofAlgHom (φ : G.Coord →ₐ[k] A) : G.Points A := φ

@[simp] theorem toAlgHom_ofAlgHom (φ : G.Coord →ₐ[k] A) :
    toAlgHom (ofAlgHom (G := G) φ) = φ := rfl

@[simp] theorem ofAlgHom_toAlgHom (f : G.Points A) : ofAlgHom (toAlgHom f) = f := rfl

theorem toAlgHom_injective : Function.Injective (toAlgHom (G := G) (A := A)) := fun _ _ h => h

instance : FunLike (G.Points A) G.Coord A where
  coe f := toAlgHom f
  coe_injective' _ _ h := toAlgHom_injective (DFunLike.coe_injective h)

@[simp] theorem toAlgHom_apply (f : G.Points A) (x : G.Coord) : toAlgHom f x = f x := rfl

@[ext]
theorem ext {f g : G.Points A} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.coe_injective (funext h)

/-- The `k`-linear map underlying a point. -/
def coordLinearMap (f : G.Points A) : G.Coord →ₗ[k] A := (toAlgHom f).toLinearMap

@[simp] theorem coordLinearMap_apply (f : G.Points A) (x : G.Coord) :
    coordLinearMap f x = f x := rfl

theorem coordLinearMap_injective :
    Function.Injective (coordLinearMap (G := G) (A := A)) := by
  intro f g h
  exact ext fun x => LinearMap.congr_fun h x

/-- **Convolution product of points.**  `(f * g)(x) = m_A ((f ⊗ g) (Δ x))`: the
group law of `G` transported to `A`-points. -/
noncomputable instance : Mul (G.Points A) where
  mul f g :=
    ofAlgHom ((Algebra.TensorProduct.lift (toAlgHom f) (toAlgHom g)
      fun _ _ => Commute.all _ _).comp (Bialgebra.comulAlgHom k G.Coord))

/-- **The identity point**, given by the counit of `O(G)`. -/
instance : One (G.Points A) where
  one := ofAlgHom ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k G.Coord))

/-- **Inversion of points**, given by the antipode of `O(G)`. -/
noncomputable instance : Inv (G.Points A) where
  inv f := ofAlgHom ((toAlgHom f).comp (AffineGroupPoints.antipodeAlgHom k G.Coord))

@[simp]
theorem one_apply (x : G.Coord) : (1 : G.Points A) x = algebraMap k A (Coalgebra.counit x) := rfl

@[simp]
theorem inv_apply (f : G.Points A) (x : G.Coord) :
    (f⁻¹ : G.Points A) x = f (HopfAlgebra.antipode k x) := rfl

/-- The convolution product of points is Mathlib's convolution product of the
underlying linear maps.  All the group laws are deduced from this. -/
theorem toConv_coordLinearMap_mul (f g : G.Points A) :
    toConv (coordLinearMap (f * g))
      = toConv (coordLinearMap f) * toConv (coordLinearMap g) := by
  apply congrArg toConv
  refine LinearMap.ext fun x => ?_
  show (Algebra.TensorProduct.lift (toAlgHom f) (toAlgHom g)
      fun _ _ => Commute.all _ _) (Coalgebra.comul (R := k) x)
    = (LinearMap.mul' k A) (TensorProduct.map (coordLinearMap f) (coordLinearMap g)
        (Coalgebra.comul (R := k) x))
  induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coordLinearMap]
  | add p q hp hq => simp [hp, hq]

theorem toConv_coordLinearMap_one :
    toConv (coordLinearMap (1 : G.Points A)) = 1 := by
  apply congrArg toConv
  refine LinearMap.ext fun x => ?_
  simp [coordLinearMap]

theorem toConv_coordLinearMap_inv (f : G.Points A) :
    toConv (coordLinearMap f⁻¹)
      = toConv ((coordLinearMap f) ∘ₗ HopfAlgebra.antipode k) := rfl

/-- **The group of `A`-points of an affine group.**  Associativity comes from
coassociativity of `Δ`, the unit laws from the counit axioms and the inverse law
from the antipode axiom; none of them is assumed. -/
noncomputable instance : Group (G.Points A) where
  mul_assoc f g h := by
    apply coordLinearMap_injective
    apply toConv_injective
    rw [toConv_coordLinearMap_mul, toConv_coordLinearMap_mul, toConv_coordLinearMap_mul,
      toConv_coordLinearMap_mul, mul_assoc]
  one_mul f := by
    apply coordLinearMap_injective
    apply toConv_injective
    rw [toConv_coordLinearMap_mul, toConv_coordLinearMap_one, one_mul]
  mul_one f := by
    apply coordLinearMap_injective
    apply toConv_injective
    rw [toConv_coordLinearMap_mul, toConv_coordLinearMap_one, mul_one]
  inv_mul_cancel f := by
    apply coordLinearMap_injective
    apply toConv_injective
    rw [toConv_coordLinearMap_mul, toConv_coordLinearMap_one, toConv_coordLinearMap_inv]
    exact convMul_algHom_comp_antipode (toAlgHom f)

@[simp]
theorem mul_apply (f g : G.Points A) (x : G.Coord) :
    (f * g) x = (LinearMap.mul' k A)
      (TensorProduct.map (coordLinearMap f) (coordLinearMap g) (Coalgebra.comul (R := k) x)) :=
  LinearMap.congr_fun (toConv_injective (toConv_coordLinearMap_mul f g)) x

/-! ### Naturality in the algebra -/

/-- **Naturality of points in the coefficient algebra.**  A `k`-algebra
homomorphism `A →ₐ[k] B` induces a homomorphism of point groups
`G.Points A →* G.Points B`. -/
noncomputable def mapAlg (G : AffineGroupHopf.{u, v} k) {A : Type w} [CommRing A] [Algebra k A]
    {B : Type w₂} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    G.Points A →* G.Points B where
  toFun f := ofAlgHom (φ.comp (toAlgHom f))
  map_one' := by
    refine ext fun x => ?_
    show φ (algebraMap k A (Coalgebra.counit x)) = algebraMap k B (Coalgebra.counit x)
    simp
  map_mul' f g := by
    refine ext fun x => ?_
    show φ ((f * g) x)
      = (ofAlgHom (φ.comp (toAlgHom f)) * ofAlgHom (φ.comp (toAlgHom g)) : G.Points B) x
    rw [mul_apply, mul_apply]
    induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coordLinearMap]
    | add p q hp hq => simp [hp, hq]

@[simp]
theorem mapAlg_apply (G : AffineGroupHopf.{u, v} k) {A : Type w} [CommRing A] [Algebra k A]
    {B : Type w₂} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (f : G.Points A) (x : G.Coord) :
    mapAlg G φ f x = φ (f x) := rfl

/-- First functor law: the identity algebra map induces the identity on
points. -/
theorem mapAlg_id (G : AffineGroupHopf.{u, v} k) (f : G.Points A) :
    mapAlg G (AlgHom.id k A) f = f := rfl

/-- Second functor law: points are functorial in the coefficient algebra. -/
theorem mapAlg_comp (G : AffineGroupHopf.{u, v} k) {A : Type w} [CommRing A] [Algebra k A]
    {B : Type w₂} [CommRing B] [Algebra k B] {C : Type w₃} [CommRing C] [Algebra k C]
    (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C) (f : G.Points A) :
    mapAlg G (ψ.comp φ) f = mapAlg G ψ (mapAlg G φ f) := rfl

end Points

/-! ### Points of a morphism of affine groups -/

namespace Hom

variable {G H : AffineGroupHopf.{u, v} k} {A : Type w} [CommRing A] [Algebra k A]

/-- **A morphism of affine groups induces a homomorphism of point groups**, in
the *covariant* direction: `φ : G → H` is a coordinate map `O(H) → O(G)`, so a
point `O(G) →ₐ[k] A` of `G` is sent to the point `O(H) → O(G) →ₐ[k] A` of
`H`. -/
noncomputable def pointsMap (φ : AffineGroupHopf.Hom G H) : G.Points A →* H.Points A where
  toFun f := Points.ofAlgHom ((Points.toAlgHom f).comp (φ : H.Coord →ₐ[k] G.Coord))
  map_one' := by
    refine Points.ext fun x => ?_
    show (1 : G.Points A) (φ x) = algebraMap k A (Coalgebra.counit x)
    rw [Points.one_apply]
    congr 1
    exact LinearMap.congr_fun (CoalgHomClass.counit_comp (φ : H.Coord →ₐc[k] G.Coord)) x
  map_mul' f g := by
    refine Points.ext fun x => ?_
    show (f * g) (φ x)
      = (Points.ofAlgHom ((Points.toAlgHom f).comp (φ : H.Coord →ₐ[k] G.Coord)) *
          Points.ofAlgHom ((Points.toAlgHom g).comp (φ : H.Coord →ₐ[k] G.Coord)) : H.Points A) x
    rw [Points.mul_apply, Points.mul_apply]
    have hcomul : TensorProduct.map ((φ : H.Coord →ₐc[k] G.Coord) : H.Coord →ₗ[k] G.Coord)
        ((φ : H.Coord →ₐc[k] G.Coord) : H.Coord →ₗ[k] G.Coord) (Coalgebra.comul (R := k) x)
        = Coalgebra.comul (R := k) (φ x) :=
      LinearMap.congr_fun (CoalgHomClass.map_comp_comul (φ : H.Coord →ₐc[k] G.Coord)) x
    rw [← hcomul]
    induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Points.coordLinearMap]
    | add p q hp hq => simp [hp, hq]

@[simp]
theorem pointsMap_apply (φ : AffineGroupHopf.Hom G H) (f : G.Points A) (x : H.Coord) :
    pointsMap (A := A) φ f x = f (φ x) := rfl

/-- The identity morphism induces the identity on points. -/
theorem pointsMap_id (G : AffineGroupHopf.{u, v} k) (f : G.Points A) :
    pointsMap (A := A) (AffineGroupHopf.Hom.id G) f = f := rfl

/-- Points of a composite morphism are the composite of the point maps.  Note
the orientations: `Hom.comp` composes coordinate algebras contravariantly, while
`pointsMap` is covariant. -/
theorem pointsMap_comp {K : AffineGroupHopf.{u, v} k}
    (ψ : AffineGroupHopf.Hom H K) (φ : AffineGroupHopf.Hom G H) (f : G.Points A) :
    pointsMap (A := A) (AffineGroupHopf.Hom.comp ψ φ) f
      = pointsMap (A := A) ψ (pointsMap (A := A) φ f) := rfl

end Hom

/-! ### Categorical packaging -/

open CategoryTheory in
/-- **The functor of points of an affine group**, `A ↦ G(A)`, as an actual
functor from commutative `k`-algebras to groups.  The two functor laws are the
`mapAlg_id` / `mapAlg_comp` proved above. -/
noncomputable def pointsFunctor (G : AffineGroupHopf.{u, v} k) :
    CommAlgCat.{w} k ⥤ GrpCat.{max v w} where
  obj A := GrpCat.of (G.Points A)
  map f := GrpCat.ofHom (Points.mapAlg G f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

open CategoryTheory in
/-- A morphism of affine groups induces a natural transformation of the
functors of points. -/
noncomputable def Hom.pointsNatTrans {G H : AffineGroupHopf.{u, v} k}
    (φ : AffineGroupHopf.Hom G H) :
    pointsFunctor.{u, v, w} G ⟶ pointsFunctor.{u, v, w} H where
  app A := GrpCat.ofHom (Hom.pointsMap (A := A) φ)
  naturality _ _ _ := rfl

/-! ### Rational and base points -/

/-- **The group of `k`-points of `G`.**  This is an abstract group *derived*
from the affine group `G`; it does not determine `G`. -/
noncomputable abbrev basePoints (G : AffineGroupHopf.{u, v} k) : Type max v u := G.Points k

/-- **The group of rational points `G(ℚ)`** of an affine `ℚ`-group.  This is the
abstract group that Hodge-theoretic adapters may expose; it must not be confused
with the affine group `G` itself. -/
noncomputable abbrev rationalPoints (G : AffineGroupHopf.{0, v} ℚ) : Type v := G.Points ℚ

end AffineGroupHopf

/-! ## A genuinely nontrivial example: `𝔾ₘ(ℚ) ≠ 1` -/

namespace AffineGroupPoints

open AffineGroupHopf

/-- The rational point of `𝔾ₘ` given by the unit `2 ∈ ℚˣ`, i.e. the algebra
homomorphism `ℚ[T, T⁻¹] → ℚ` sending `T ↦ 2`. -/
noncomputable def twoPoint : (multiplicativeGroup ℚ).Points ℚ :=
  Points.ofAlgHom (AddMonoidAlgebra.lift ℚ ℚ ℤ
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 (2 : ℚ) (by norm_num)))))

@[simp]
theorem twoPoint_T : twoPoint (LaurentPolynomial.T 1) = 2 := by
  show (AddMonoidAlgebra.lift ℚ ℚ ℤ _) (LaurentPolynomial.T 1) = 2
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
  simp

/-- The convolution product of points really is the multiplication of units in
`𝔾ₘ`: the square of the point `T ↦ 2` is the point `T ↦ 4`.  (`erw` is needed
only because the coordinate algebra of `multiplicativeGroup ℚ` is reached
through the structure projection, so the coalgebra instance is not syntactically
Mathlib's.) -/
theorem twoPoint_mul_twoPoint_T : (twoPoint * twoPoint) (LaurentPolynomial.T 1) = 4 := by
  rw [Points.mul_apply]
  erw [LaurentPolynomial.comul_T]
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Points.coordLinearMap_apply, twoPoint_T]
  norm_num

/-- **Anti-vacuity of the points functor.**  The group of rational points of
`𝔾ₘ` has an element different from the identity, so the theory does not collapse
to the trivial group. -/
theorem exists_ne_one_points_multiplicativeGroup :
    ∃ g : (multiplicativeGroup ℚ).Points ℚ, g ≠ 1 := by
  refine ⟨twoPoint, ?_⟩
  intro h
  have h1 : twoPoint (LaurentPolynomial.T 1)
      = (1 : (multiplicativeGroup ℚ).Points ℚ) (LaurentPolynomial.T 1) := by rw [h]
  rw [twoPoint_T, AffineGroupHopf.Points.one_apply] at h1
  simp [LaurentPolynomial.counit_T] at h1

end AffineGroupPoints

end VasiuICM

#print axioms VasiuICM.AffineGroupHopf.pointsFunctor
#print axioms VasiuICM.AffineGroupHopf.Hom.pointsNatTrans
#print axioms VasiuICM.AffineGroupPoints.exists_ne_one_points_multiplicativeGroup
