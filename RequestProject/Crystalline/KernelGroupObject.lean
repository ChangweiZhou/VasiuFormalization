import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp_

/-!
# Kernels of homomorphisms of group objects

This module supplies the categorical machinery needed to put an **actual group
structure** on the kernel of a homomorphism of group objects in a cartesian
monoidal category.  It is used in
`RequestProject/Crystalline/TorsionScheme.lean` to endow the actual `n`-torsion
scheme `G[n] = G ×_{[n], G, e} S` of a commutative group scheme with its group
scheme structure, i.e. for the objects consumed by Va3, §5.2.2 (the
`p`-divisible group of an abelian scheme) and §5.4 (local deformation).

The strategy is the standard functor-of-points one, but carried out with
*actual* objects: the presheaf of groups

```text
T ↦ ker ((T ⟶ G) → (T ⟶ H))
```

is defined as an actual subgroup of the actual hom-group `T ⟶ G`, and an object
representing it acquires an actual `CategoryTheory.GrpObj` structure through
`CategoryTheory.GrpObj.ofRepresentableBy`.  No `Points : A → Group`
stand-in is used: the resulting structure consists of actual morphisms of the
ambient category.

## Main declarations

* `VasiuICM.kerSubgroup` — the kernel of `(· ≫ f)` as an actual subgroup of the
  hom-group `T ⟶ G`.
* `VasiuICM.kerFunctor` — the associated presheaf of groups.
* `VasiuICM.grpObjOfKernelRepresentableBy` — a representing object of
  `kerFunctor f` is a group object.
* `VasiuICM.isCommMonObj_of_kernel_representableBy` — that group object is
  commutative as soon as `G` is.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

namespace VasiuICM

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {G H : C} [GrpObj G] [GrpObj H]

/-- The **kernel subgroup** of the group homomorphism `(· ≫ f) : (T ⟶ G) → (T ⟶ H)`
induced by a homomorphism of group objects `f : G ⟶ H`. -/
@[simps]
def kerSubgroup (f : G ⟶ H) [IsMonHom f] (T : C) : Subgroup (T ⟶ G) where
  carrier := {a | a ≫ f = 1}
  mul_mem' {a b} ha hb := by
    show (a * b) ≫ f = 1
    rw [MonObj.mul_comp, show a ≫ f = 1 from ha, show b ≫ f = 1 from hb]
    exact _root_.one_mul 1
  one_mem' := MonObj.one_comp f
  inv_mem' {a} ha := by
    show a⁻¹ ≫ f = 1
    rw [GrpObj.inv_comp, show a ≫ f = 1 from ha, inv_one]

/-- The **presheaf of kernels** `T ↦ ker ((T ⟶ G) → (T ⟶ H))` attached to a
homomorphism of group objects `f : G ⟶ H`. -/
def kerFunctor (f : G ⟶ H) [IsMonHom f] : Cᵒᵖ ⥤ GrpCat.{v} where
  obj T := GrpCat.of (kerSubgroup f T.unop)
  map {T T'} φ := GrpCat.ofHom
    { toFun a := ⟨φ.unop ≫ a.1, by
        show (φ.unop ≫ a.1) ≫ f = 1
        rw [Category.assoc, show a.1 ≫ f = 1 from a.2, MonObj.comp_one]⟩
      map_one' := Subtype.ext (MonObj.comp_one _)
      map_mul' a b := Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id T := GrpCat.hom_ext (MonoidHom.ext fun a => Subtype.ext (Category.id_comp a.1))
  map_comp φ ψ := by
    ext a
    exact Category.assoc _ _ a.1

/-- In a commutative monoid object, the `n`-th power (for the hom-monoid structure)
of a homomorphism of monoid objects is again a homomorphism of monoid objects.
This is what makes multiplication by `n` a homomorphism of group schemes. -/
instance isMonHom_pow [BraidedCategory C] {M N : C} [MonObj M] [MonObj N] [IsCommMonObj N]
    (f : M ⟶ N) [IsMonHom f] :
    ∀ n : ℕ, IsMonHom (f ^ n)
  | 0 => by
    rw [pow_zero]
    exact inferInstanceAs (IsMonHom (toUnit M ≫ η))
  | (k + 1) => by
    haveI := isMonHom_pow f k
    rw [pow_succ]
    exact inferInstanceAs (IsMonHom (lift (f ^ k) f ≫ μ))

/-- **An object representing the kernel presheaf is a group object.**

If `K` represents `T ↦ ker ((T ⟶ G) → (T ⟶ H))`, then `K` carries an actual
group-object structure, given by actual morphisms of `C`. -/
def grpObjOfKernelRepresentableBy (K : C) (f : G ⟶ H) [IsMonHom f]
    (α : (kerFunctor f ⋙ forget _).RepresentableBy K) : GrpObj K :=
  GrpObj.ofRepresentableBy K (kerFunctor f) α

/-- The representing isomorphism of the kernel presheaf is multiplicative. -/
lemma kernel_homEquiv_mul [BraidedCategory C] (K : C) (f : G ⟶ H) [IsMonHom f]
    (α : (kerFunctor f ⋙ forget _).RepresentableBy K) {T : C} (a b : T ⟶ K) :
    letI := grpObjOfKernelRepresentableBy K f α
    α.homEquiv (a * b) = α.homEquiv a * α.homEquiv b := by
  letI := grpObjOfKernelRepresentableBy K f α
  exact ((yonedaGrpObjIsoOfRepresentableBy K (kerFunctor f) α).hom.app
    (Opposite.op T)).hom.map_mul a b

/-- **A pointwise criterion for being a homomorphism of monoid objects.**

If composition with `i : K ⟶ M` preserves the unit and the multiplication of
the hom-monoids `(T ⟶ K) → (T ⟶ M)` for every `T`, then `i` is an actual
homomorphism of monoid objects.  This is the Yoneda form of `IsMonHom`, and it
is what makes the inclusion of an actual kernel a homomorphism. -/
lemma isMonHom_of_pointwise {K M : C} [MonObj K] [MonObj M] (i : K ⟶ M)
    (h1 : ∀ {T : C}, (1 : T ⟶ K) ≫ i = 1)
    (hmul : ∀ {T : C} (a b : T ⟶ K), (a * b) ≫ i = (a ≫ i) * (b ≫ i)) :
    IsMonHom i where
  one_hom := by rw [MonObj.one_eq_one, h1, ← MonObj.one_eq_one]
  mul_hom := by
    rw [MonObj.mul_eq_mul K, hmul, MonObj.mul_eq_mul M, MonObj.comp_mul]
    simp

/-- **The inclusion of an actual kernel is a homomorphism of group objects.**

If `K` represents the kernel presheaf of `f : G ⟶ H` through `α`, and `i : K ⟶ G`
is the morphism inducing `α` (i.e. `α.homEquiv a` is `a ≫ i`), then `i` is a
homomorphism for the group-object structure transported to `K`.  For the torsion
scheme `G[n]` of `RequestProject/Crystalline/TorsionScheme.lean` this says that
the actual inclusion `G[n] ⟶ G` is a homomorphism of group schemes. -/
lemma isMonHom_of_kernel_representableBy [BraidedCategory C] (K : C) (f : G ⟶ H) [IsMonHom f]
    (α : (kerFunctor f ⋙ forget _).RepresentableBy K) (i : K ⟶ G)
    (hi : ∀ {T : C} (a : T ⟶ K), ((α.homEquiv a).1 : T ⟶ G) = a ≫ i) :
    letI := grpObjOfKernelRepresentableBy K f α
    IsMonHom i := by
  letI := grpObjOfKernelRepresentableBy K f α
  have hmul : ∀ {T : C} (a b : T ⟶ K), (a * b) ≫ i = (a ≫ i) * (b ≫ i) := by
    intro T a b
    rw [← hi, ← hi, ← hi, kernel_homEquiv_mul K f α]
    rfl
  refine isMonHom_of_pointwise i (fun {T} => ?_) hmul
  let e : (T ⟶ K) ≃* kerSubgroup f T :=
    { toEquiv := α.homEquiv, map_mul' := kernel_homEquiv_mul K f α }
  have h : ((e 1).1 : T ⟶ G) = ((1 : kerSubgroup f T) : T ⟶ G) := by
    rw [e.map_one]
  rw [← hi]
  exact h

/-- **The kernel of a homomorphism out of a commutative group object is
commutative.** -/
lemma isCommMonObj_of_kernel_representableBy [BraidedCategory C] [IsCommMonObj G]
    (K : C) (f : G ⟶ H) [IsMonHom f]
    (α : (kerFunctor f ⋙ forget _).RepresentableBy K) :
    letI := grpObjOfKernelRepresentableBy K f α
    IsCommMonObj K := by
  letI := grpObjOfKernelRepresentableBy K f α
  rw [isCommMonObj_iff_isMulCommutative]
  intro T
  haveI : IsMulCommutative (T ⟶ G) := (isCommMonObj_iff_isMulCommutative G).mp ‹_› T
  refine ⟨⟨fun a b => α.homEquiv.injective ?_⟩⟩
  rw [kernel_homEquiv_mul K f α, kernel_homEquiv_mul K f α]
  exact Subtype.ext (mul_comm _ _)

end VasiuICM
