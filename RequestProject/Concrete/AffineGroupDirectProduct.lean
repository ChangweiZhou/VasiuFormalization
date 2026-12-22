import Mathlib.RingTheory.FiniteStability
import RequestProject.Concrete.AffineClosedSubgroup

/-!
# The direct product of two represented affine groups

Vasiu's Lemma 3.1.6 (`math/0307098`, 3.1.6) forms the actual product group
scheme `T_R × G_R^{0,der}` and divides it by a finite flat central subgroup.
The blueprint layer used to model that product by a caller-chosen operation
`product : GroupScheme → GroupScheme → GroupScheme` on an arbitrary type.  This
file removes that defect by *constructing* the product of two objects of
`VasiuICM.AffineGroupHopf k`.

Mathematically the construction is the classical one: the coordinate algebra of
a product of affine group schemes is the tensor product of the coordinate
algebras,

```text
O(G ×_k H)  =  O(G) ⊗_k O(H),
```

with the tensor-product Hopf structure (Mathlib's
`HopfAlgebra` instance on `A ⊗[R] B`).  Finite type of the tensor product is
proved from finite type of the factors.

Contents:

* `VasiuICM.AffineGroupHopf.directProduct` — the product affine group.
* `directProductFst` / `directProductSnd` — the two projections, as actual
  morphisms of affine groups (i.e. as actual bialgebra maps in the opposite
  direction).
* `pointsDirectProductEquiv` — the anti-vacuity theorem: for **every**
  commutative `k`-algebra `A` the group of `A`-points of the product is the
  actual direct product of the groups of `A`-points, compatibly with the two
  projections.  The product is therefore the product group scheme and not a
  repackaged tensor product.

This module deliberately introduces no new notion of affine group: it consumes
`VasiuICM.AffineGroupHopf` and its morphisms read-only.
-/

namespace VasiuICM

universe u v w

open TensorProduct

namespace AffineGroupHopf

variable {k : Type u} [CommRing k]

/-! ## The bialgebra inclusions of the tensor factors -/

section Include

variable (k)
variable (A B : Type v) [CommRing A] [CommRing B] [Bialgebra k A] [Bialgebra k B]

/-- The bialgebra map `A →ₐc[k] A ⊗[k] B`, `a ↦ a ⊗ 1`.  Contravariantly this is
the first projection of the product of affine groups. -/
noncomputable def tensorIncludeLeft : A →ₐc[k] (A ⊗[k] B) :=
  (Bialgebra.TensorProduct.map (BialgHom.id k A) (Bialgebra.unitBialgHom k B)).comp
    ((Bialgebra.TensorProduct.rid k k A).symm : A →ₐc[k] A ⊗[k] k)

/-- The bialgebra map `B →ₐc[k] A ⊗[k] B`, `b ↦ 1 ⊗ b`.  Contravariantly this is
the second projection of the product of affine groups. -/
noncomputable def tensorIncludeRight : B →ₐc[k] (A ⊗[k] B) :=
  (Bialgebra.TensorProduct.map (Bialgebra.unitBialgHom k A) (BialgHom.id k B)).comp
    ((Bialgebra.TensorProduct.lid k B).symm : B →ₐc[k] k ⊗[k] B)

variable {k A B}

@[simp]
theorem tensorIncludeLeft_apply (a : A) :
    tensorIncludeLeft k A B a = a ⊗ₜ[k] (1 : B) := by
  show (Bialgebra.TensorProduct.map (BialgHom.id k A) (Bialgebra.unitBialgHom k B))
      ((Bialgebra.TensorProduct.rid k k A).symm a) = _
  rw [Bialgebra.TensorProduct.rid_symm_apply]
  simp [Bialgebra.TensorProduct.map_tmul]

@[simp]
theorem tensorIncludeRight_apply (b : B) :
    tensorIncludeRight k A B b = (1 : A) ⊗ₜ[k] b := by
  show (Bialgebra.TensorProduct.map (Bialgebra.unitBialgHom k A) (BialgHom.id k B))
      ((Bialgebra.TensorProduct.lid k B).symm b) = _
  rw [Bialgebra.TensorProduct.lid_symm_apply]
  simp [Bialgebra.TensorProduct.map_tmul]

end Include

/-! ## The product affine group -/

/-- **The direct product `G × H` of two represented affine groups.**

Its coordinate algebra is the actual tensor product `O(G) ⊗[k] O(H)` with the
tensor-product Hopf-algebra structure; finite type is proved, not assumed.
This is the actual product group scheme of the source, replacing the former
caller-chosen operation `product` of the derived-centre blueprint. -/
noncomputable def directProduct (G H : AffineGroupHopf.{u, v} k) :
    AffineGroupHopf.{u, v} k where
  Coord := G.Coord ⊗[k] H.Coord
  finiteTypeCoord :=
    Algebra.FiniteType.trans (S := G.Coord) inferInstance
      (Algebra.FiniteType.baseChange (R := k) (A := H.Coord) (B := G.Coord))

@[simp]
theorem directProduct_Coord (G H : AffineGroupHopf.{u, v} k) :
    (directProduct G H).Coord = (G.Coord ⊗[k] H.Coord) := rfl

/-- **The first projection `G × H → G`**, as an actual morphism of affine
groups: contravariantly it is the bialgebra map `O(G) → O(G) ⊗ O(H)`,
`a ↦ a ⊗ 1`. -/
noncomputable def directProductFst (G H : AffineGroupHopf.{u, v} k) :
    AffineGroupHopf.Hom (directProduct G H) G :=
  tensorIncludeLeft k G.Coord H.Coord

/-- **The second projection `G × H → H`**, as an actual morphism of affine
groups: contravariantly it is the bialgebra map `O(H) → O(G) ⊗ O(H)`,
`b ↦ 1 ⊗ b`. -/
noncomputable def directProductSnd (G H : AffineGroupHopf.{u, v} k) :
    AffineGroupHopf.Hom (directProduct G H) H :=
  tensorIncludeRight k G.Coord H.Coord

@[simp]
theorem directProductFst_apply (G H : AffineGroupHopf.{u, v} k) (a : G.Coord) :
    directProductFst G H a = a ⊗ₜ[k] (1 : H.Coord) :=
  tensorIncludeLeft_apply a

@[simp]
theorem directProductSnd_apply (G H : AffineGroupHopf.{u, v} k) (b : H.Coord) :
    directProductSnd G H b = (1 : G.Coord) ⊗ₜ[k] b :=
  tensorIncludeRight_apply b

/-! ## The projections are schematically dominant -/

/-- The retraction `O(G) ⊗ O(H) →ₐ[k] O(G)` obtained by evaluating the second
factor at the identity section, i.e. by applying the counit of `O(H)`. -/
noncomputable def directProductRetractFst (G H : AffineGroupHopf.{u, v} k) :
    (directProduct G H).Coord →ₐ[k] G.Coord :=
  Algebra.TensorProduct.lift (AlgHom.id k G.Coord)
    ((Algebra.ofId k G.Coord).comp H.counitAlgHom) fun _ _ => Commute.all _ _

/-- The retraction `O(G) ⊗ O(H) →ₐ[k] O(H)` obtained by evaluating the first
factor at the identity section. -/
noncomputable def directProductRetractSnd (G H : AffineGroupHopf.{u, v} k) :
    (directProduct G H).Coord →ₐ[k] H.Coord :=
  Algebra.TensorProduct.lift ((Algebra.ofId k H.Coord).comp G.counitAlgHom)
    (AlgHom.id k H.Coord) fun _ _ => Commute.all _ _

/-- **The coordinate map of the first projection is injective**: the projection
`G × H → G` is schematically dominant.  The retraction is "evaluate the second
coordinate at the identity", which exists because every affine group has an
identity section (its counit). -/
theorem directProductFst_coord_injective (G H : AffineGroupHopf.{u, v} k) :
    Function.Injective (directProductFst G H : G.Coord → (directProduct G H).Coord) := by
  have hleft : Function.LeftInverse (directProductRetractFst G H)
      (directProductFst G H : G.Coord → (directProduct G H).Coord) := by
    intro a
    rw [directProductFst_apply]
    show (Algebra.TensorProduct.lift _ _ _) (a ⊗ₜ[k] (1 : H.Coord)) = a
    rw [Algebra.TensorProduct.lift_tmul]
    simp [AffineGroupHopf.counitAlgHom]
  exact hleft.injective

/-- **The coordinate map of the second projection is injective**: the
projection `G × H → H` is schematically dominant. -/
theorem directProductSnd_coord_injective (G H : AffineGroupHopf.{u, v} k) :
    Function.Injective (directProductSnd G H : H.Coord → (directProduct G H).Coord) := by
  have hleft : Function.LeftInverse (directProductRetractSnd G H)
      (directProductSnd G H : H.Coord → (directProduct G H).Coord) := by
    intro b
    rw [directProductSnd_apply]
    show (Algebra.TensorProduct.lift _ _ _) ((1 : G.Coord) ⊗ₜ[k] b) = b
    rw [Algebra.TensorProduct.lift_tmul]
    simp [AffineGroupHopf.counitAlgHom]
  exact hleft.injective

/-! ## The product really is the product, on all points -/

section Points

variable {G H : AffineGroupHopf.{u, v} k} {A : Type w} [CommRing A] [Algebra k A]

/-- The pair of projections, as a group homomorphism
`(G × H)(A) → G(A) × H(A)`. -/
noncomputable def directProductPointsHom :
    (directProduct G H).Points A →* G.Points A × H.Points A :=
  (Hom.pointsMap (A := A) (directProductFst G H)).prod
    (Hom.pointsMap (A := A) (directProductSnd G H))

@[simp]
theorem directProductPointsHom_fst (f : (directProduct G H).Points A) (a : G.Coord) :
    (directProductPointsHom f).1 a = f (a ⊗ₜ[k] (1 : H.Coord)) := by
  show f ((directProductFst G H) a) = _
  rw [directProductFst_apply]

@[simp]
theorem directProductPointsHom_snd (f : (directProduct G H).Points A) (b : H.Coord) :
    (directProductPointsHom f).2 b = f ((1 : G.Coord) ⊗ₜ[k] b) := by
  show f ((directProductSnd G H) b) = _
  rw [directProductSnd_apply]

/-- **The group of `A`-points of the product affine group is the direct product
of the groups of `A`-points**, for every commutative `k`-algebra `A`, and the
isomorphism is given by the two projections.

This is the anti-vacuity theorem for `directProduct`: it shows the tensor
product of coordinate algebras really represents the product group functor. -/
noncomputable def pointsDirectProductEquiv :
    (directProduct G H).Points A ≃* G.Points A × H.Points A where
  toFun := directProductPointsHom
  invFun := fun p =>
    Points.ofAlgHom (Algebra.TensorProduct.lift (Points.toAlgHom p.1) (Points.toAlgHom p.2)
      fun _ _ => Commute.all _ _)
  left_inv := by
    intro f
    refine Points.toAlgHom_injective (Algebra.TensorProduct.ext' fun a b => ?_)
    have hab : (a ⊗ₜ[k] b : G.Coord ⊗[k] H.Coord)
        = (a ⊗ₜ[k] (1 : H.Coord)) * ((1 : G.Coord) ⊗ₜ[k] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hmul := map_mul (Points.toAlgHom f) (a ⊗ₜ[k] (1 : H.Coord))
      ((1 : G.Coord) ⊗ₜ[k] b)
    rw [← hab] at hmul
    simp only [Points.toAlgHom_ofAlgHom, Algebra.TensorProduct.lift_tmul,
      Points.toAlgHom_apply, directProductPointsHom_fst, directProductPointsHom_snd]
    simpa using! hmul.symm
  right_inv := by
    intro p
    refine Prod.ext (Points.ext fun a => ?_) (Points.ext fun b => ?_)
    · rw [directProductPointsHom_fst]
      show (Algebra.TensorProduct.lift (Points.toAlgHom p.1) (Points.toAlgHom p.2)
        (fun _ _ => Commute.all _ _)) (a ⊗ₜ[k] (1 : H.Coord)) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    · rw [directProductPointsHom_snd]
      show (Algebra.TensorProduct.lift (Points.toAlgHom p.1) (Points.toAlgHom p.2)
        (fun _ _ => Commute.all _ _)) ((1 : G.Coord) ⊗ₜ[k] b) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
  map_mul' := map_mul directProductPointsHom

@[simp]
theorem pointsDirectProductEquiv_apply (f : (directProduct G H).Points A) :
    pointsDirectProductEquiv f = directProductPointsHom f := rfl

end Points

end AffineGroupHopf

end VasiuICM

#print axioms VasiuICM.AffineGroupHopf.directProduct
