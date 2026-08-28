import RequestProject.Crystalline.KernelGroupObject

/-!
# Fibre products of group objects

This module is the exact analogue, for **fibre products**, of the kernel
machinery of `RequestProject/Crystalline/KernelGroupObject.lean`: it puts an
*actual group structure* on an object representing the presheaf of pairs

```text
T ↦ {(a, b) ∈ (T ⟶ G) × (T ⟶ H) | a ≫ f = b ≫ g}
```

attached to two homomorphisms of group objects `f : G ⟶ A`, `g : H ⟶ A` in a
cartesian monoidal category.

It is used in `RequestProject/Crystalline/GroupSchemeFibreProduct.lean` to endow
the actual fibre product `B ×_A E` of commutative group schemes with its group
scheme structure, and hence — in
`RequestProject/Crystalline/VectorExtensionPullback.lean` — to construct the
**pullback `f^*X` of a vector extension along a homomorphism of the base group
scheme** (B. Mazur and W. Messing, *Universal extensions and one dimensional
crystalline cohomology*, LNM 370, Ch. I; W. Messing, *The crystals associated to
Barsotti–Tate groups*, LNM 264, Ch. I), the construction that the informal
source uses to trivialise an extension after an fppf base change.

As in the kernel case, the strategy is the functor-of-points one carried out
with *actual* objects: the presheaf of groups is defined as an actual subgroup
of the actual product of the actual hom-groups, and a representing object
acquires an actual `CategoryTheory.GrpObj` structure through
`CategoryTheory.GrpObj.ofRepresentableBy`.

## Main declarations

* `VasiuICM.fibProdSubgroup` — the pairs with equal composites, as an actual
  subgroup of `(T ⟶ G) × (T ⟶ H)`.
* `VasiuICM.fibProdFunctor` — the associated presheaf of groups.
* `VasiuICM.grpObjOfFibProdRepresentableBy` — a representing object of
  `fibProdFunctor f g` is a group object.
* `VasiuICM.isCommMonObj_of_fibProd_representableBy` — that group object is
  commutative as soon as `G` and `H` are.
* `VasiuICM.isMonHom_fst_of_fibProd_representableBy`,
  `VasiuICM.isMonHom_snd_of_fibProd_representableBy` — the two projections are
  homomorphisms of group objects.
* `VasiuICM.isMonHom_of_comp_fibProd_projections` — a morphism into the fibre
  product is a homomorphism as soon as both its components are.
* `VasiuICM.fibProd_hom_ext` — a morphism into the fibre product is determined
  by its two components.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

namespace VasiuICM

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {G H A : C} [GrpObj G] [GrpObj H] [GrpObj A]

/-- The **fibre-product subgroup** of `(T ⟶ G) × (T ⟶ H)` attached to two
homomorphisms of group objects `f : G ⟶ A` and `g : H ⟶ A`: the pairs whose
composites with `f` and `g` agree.  This is the functor of points of the fibre
product `G ×_A H`. -/
@[simps]
def fibProdSubgroup (f : G ⟶ A) (g : H ⟶ A) [IsMonHom f] [IsMonHom g] (T : C) :
    Subgroup ((T ⟶ G) × (T ⟶ H)) where
  carrier := {p | p.1 ≫ f = p.2 ≫ g}
  mul_mem' {a b} ha hb := by
    show (a.1 * b.1) ≫ f = (a.2 * b.2) ≫ g
    rw [MonObj.mul_comp, MonObj.mul_comp, show a.1 ≫ f = a.2 ≫ g from ha,
      show b.1 ≫ f = b.2 ≫ g from hb]
  one_mem' := by
    show (1 : T ⟶ G) ≫ f = (1 : T ⟶ H) ≫ g
    rw [MonObj.one_comp, MonObj.one_comp]
  inv_mem' {a} ha := by
    show a.1⁻¹ ≫ f = a.2⁻¹ ≫ g
    rw [GrpObj.inv_comp, GrpObj.inv_comp, show a.1 ≫ f = a.2 ≫ g from ha]

/-- The **presheaf of fibre products** `T ↦ {(a, b) | a ≫ f = b ≫ g}` attached
to two homomorphisms of group objects. -/
def fibProdFunctor (f : G ⟶ A) (g : H ⟶ A) [IsMonHom f] [IsMonHom g] : Cᵒᵖ ⥤ GrpCat.{v} where
  obj T := GrpCat.of (fibProdSubgroup f g T.unop)
  map {T T'} φ := GrpCat.ofHom
    { toFun a := ⟨(φ.unop ≫ a.1.1, φ.unop ≫ a.1.2), by
        show (φ.unop ≫ a.1.1) ≫ f = (φ.unop ≫ a.1.2) ≫ g
        rw [Category.assoc, Category.assoc, show a.1.1 ≫ f = a.1.2 ≫ g from a.2]⟩
      map_one' := Subtype.ext (Prod.ext (MonObj.comp_one _) (MonObj.comp_one _))
      map_mul' a b := Subtype.ext (Prod.ext (MonObj.comp_mul _ _ _) (MonObj.comp_mul _ _ _)) }
  map_id T := GrpCat.hom_ext (MonoidHom.ext fun a =>
    Subtype.ext (Prod.ext (Category.id_comp a.1.1) (Category.id_comp a.1.2)))
  map_comp φ ψ := by
    ext a
    · exact Category.assoc _ _ a.1.1
    · exact Category.assoc _ _ a.1.2

variable {f : G ⟶ A} {g : H ⟶ A} [IsMonHom f] [IsMonHom g]

/-- **An object representing the fibre-product presheaf is a group object.**

If `P` represents `T ↦ {(a, b) ∈ (T ⟶ G) × (T ⟶ H) | a ≫ f = b ≫ g}`, then `P`
carries an actual group-object structure, given by actual morphisms of `C`. -/
def grpObjOfFibProdRepresentableBy (P : C)
    (α : (fibProdFunctor f g ⋙ forget _).RepresentableBy P) : GrpObj P :=
  GrpObj.ofRepresentableBy P (fibProdFunctor f g) α

/-- The representing isomorphism of the fibre-product presheaf is
multiplicative. -/
lemma fibProd_homEquiv_mul [BraidedCategory C] (P : C)
    (α : (fibProdFunctor f g ⋙ forget _).RepresentableBy P) {T : C} (a b : T ⟶ P) :
    letI := grpObjOfFibProdRepresentableBy P α
    α.homEquiv (a * b) = α.homEquiv a * α.homEquiv b := by
  letI := grpObjOfFibProdRepresentableBy P α
  exact ((yonedaGrpObjIsoOfRepresentableBy P (fibProdFunctor f g) α).hom.app
    (Opposite.op T)).hom.map_mul a b

section Projections

variable [BraidedCategory C] (P : C)
  (α : (fibProdFunctor f g ⋙ forget _).RepresentableBy P) (p₁ : P ⟶ G) (p₂ : P ⟶ H)

/-- **The first projection of an actual fibre product is a homomorphism of group
objects.** -/
lemma isMonHom_fst_of_fibProd_representableBy
    (h₁ : ∀ {T : C} (a : T ⟶ P), ((α.homEquiv a).1).1 = a ≫ p₁) :
    letI := grpObjOfFibProdRepresentableBy P α
    IsMonHom p₁ := by
  letI := grpObjOfFibProdRepresentableBy P α
  have hmul : ∀ {T : C} (a b : T ⟶ P), (a * b) ≫ p₁ = (a ≫ p₁) * (b ≫ p₁) := by
    intro T a b
    rw [← h₁, ← h₁, ← h₁, fibProd_homEquiv_mul P α]
    rfl
  refine isMonHom_of_pointwise p₁ (fun {T} => ?_) hmul
  let e : (T ⟶ P) ≃* fibProdSubgroup f g T :=
    { toEquiv := α.homEquiv, map_mul' := fibProd_homEquiv_mul P α }
  have h : ((e 1).1).1 = ((1 : fibProdSubgroup f g T) : (T ⟶ G) × (T ⟶ H)).1 := by
    rw [e.map_one]
  rw [← h₁]
  exact h

/-- **The second projection of an actual fibre product is a homomorphism of
group objects.** -/
lemma isMonHom_snd_of_fibProd_representableBy
    (h₂ : ∀ {T : C} (a : T ⟶ P), ((α.homEquiv a).1).2 = a ≫ p₂) :
    letI := grpObjOfFibProdRepresentableBy P α
    IsMonHom p₂ := by
  letI := grpObjOfFibProdRepresentableBy P α
  have hmul : ∀ {T : C} (a b : T ⟶ P), (a * b) ≫ p₂ = (a ≫ p₂) * (b ≫ p₂) := by
    intro T a b
    rw [← h₂, ← h₂, ← h₂, fibProd_homEquiv_mul P α]
    rfl
  refine isMonHom_of_pointwise p₂ (fun {T} => ?_) hmul
  let e : (T ⟶ P) ≃* fibProdSubgroup f g T :=
    { toEquiv := α.homEquiv, map_mul' := fibProd_homEquiv_mul P α }
  have h : ((e 1).1).2 = ((1 : fibProdSubgroup f g T) : (T ⟶ G) × (T ⟶ H)).2 := by
    rw [e.map_one]
  rw [← h₂]
  exact h

omit [BraidedCategory C] in
/-- **A morphism into the fibre product is determined by its two components.** -/
lemma fibProd_hom_ext
    (h₁ : ∀ {T : C} (a : T ⟶ P), ((α.homEquiv a).1).1 = a ≫ p₁)
    (h₂ : ∀ {T : C} (a : T ⟶ P), ((α.homEquiv a).1).2 = a ≫ p₂)
    {T : C} {a b : T ⟶ P} (e₁ : a ≫ p₁ = b ≫ p₁) (e₂ : a ≫ p₂ = b ≫ p₂) : a = b := by
  refine α.homEquiv.injective (Subtype.ext (Prod.ext ?_ ?_))
  · rw [h₁, h₁, e₁]
  · rw [h₂, h₂, e₂]

/-- **A morphism into the fibre product is a homomorphism of group objects as
soon as both of its components are.** -/
lemma isMonHom_of_comp_fibProd_projections {K : C} [GrpObj K] (i : K ⟶ P)
    (h₁ : ∀ {T : C} (a : T ⟶ P), ((α.homEquiv a).1).1 = a ≫ p₁)
    (h₂ : ∀ {T : C} (a : T ⟶ P), ((α.homEquiv a).1).2 = a ≫ p₂)
    (hi₁ : IsMonHom (i ≫ p₁)) (hi₂ : IsMonHom (i ≫ p₂)) :
    letI := grpObjOfFibProdRepresentableBy P α
    IsMonHom i := by
  letI := grpObjOfFibProdRepresentableBy P α
  haveI := hi₁
  haveI := hi₂
  haveI := isMonHom_fst_of_fibProd_representableBy P α p₁ h₁
  haveI := isMonHom_snd_of_fibProd_representableBy P α p₂ h₂
  refine isMonHom_of_pointwise i (fun {T} => ?_) (fun {T} a b => ?_)
  · refine fibProd_hom_ext P α p₁ p₂ h₁ h₂ ?_ ?_
    · rw [Category.assoc, MonObj.one_comp, MonObj.one_comp]
    · rw [Category.assoc, MonObj.one_comp, MonObj.one_comp]
  · refine fibProd_hom_ext P α p₁ p₂ h₁ h₂ ?_ ?_
    · rw [Category.assoc, MonObj.mul_comp, MonObj.mul_comp, Category.assoc,
        Category.assoc]
    · rw [Category.assoc, MonObj.mul_comp, MonObj.mul_comp, Category.assoc,
        Category.assoc]

end Projections

/-- **The fibre product of commutative group objects is commutative.** -/
lemma isCommMonObj_of_fibProd_representableBy [BraidedCategory C]
    [IsCommMonObj G] [IsCommMonObj H] (P : C)
    (α : (fibProdFunctor f g ⋙ forget _).RepresentableBy P) :
    letI := grpObjOfFibProdRepresentableBy P α
    IsCommMonObj P := by
  letI := grpObjOfFibProdRepresentableBy P α
  rw [isCommMonObj_iff_isMulCommutative]
  intro T
  haveI : IsMulCommutative (T ⟶ G) := (isCommMonObj_iff_isMulCommutative G).mp ‹_› T
  haveI : IsMulCommutative (T ⟶ H) := (isCommMonObj_iff_isMulCommutative H).mp ‹_› T
  refine ⟨⟨fun a b => α.homEquiv.injective ?_⟩⟩
  rw [fibProd_homEquiv_mul P α, fibProd_homEquiv_mul P α]
  exact Subtype.ext (mul_comm _ _)

end VasiuICM
