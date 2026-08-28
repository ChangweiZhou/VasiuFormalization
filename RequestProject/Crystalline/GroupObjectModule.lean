import Mathlib

/-!
# Module structures on `Hom`-groups of commutative group objects

Informal source reference (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 §5.2.2 speaks of "the Dieudonné module `M` of the `p`-divisible group",
  a `W(k)`-module.  Classically that `W(k)`-module structure is *not* chosen:
  it comes from the fact that the coefficient object (the Witt group scheme
  `W_n`) is a **module scheme** over `W(k)`, so that the abelian group
  `Hom_{k-groups}(G, W_n)` inherits a `W(k)`-action by post-composition.

This file isolates exactly that mechanism, purely category-theoretically:
for a commutative group object `M` of a cartesian monoidal category equipped
with an action of a commutative ring `Λ` by group-object endomorphisms
(`ModuleObj`), each `Hom`-group `X ⟶ M` becomes an actual `Λ`-module
`HomModule`.  Pre-composition in `X` and post-composition along a
`Λ`-equivariant morphism of module objects are actual `Λ`-linear maps.

Nothing here is specific to schemes; it is applied in
`RequestProject/Crystalline/HomWittCandidateModule.lean` to the actual
commutative group schemes of an actual `VasiuICM.PDivisibleGroup`.

## Main declarations

* `Va3.Dieudonne.ModuleObj` — a `Λ`-module-object structure on a commutative
  group object.
* `Va3.Dieudonne.HomModule` — the `Λ`-module `X ⟶ M`.
* `Va3.Dieudonne.HomModule.precomp` — pre-composition, `Λ`-linear.
* `Va3.Dieudonne.HomModule.postcomp` — post-composition along an equivariant
  morphism, `Λ`-linear.
* `Va3.Dieudonne.HomModule.postcompSemilinear` — post-composition along a
  `σ`-equivariant morphism, `σ`-semilinear.  This is the source of the
  semilinearity of the Frobenius on the Dieudonné module.
-/

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace Va3
namespace Dieudonne

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- **A `Λ`-module-object structure on a commutative group object `M`.**

The data are, for each scalar `a : Λ`, an actual endomorphism `act a : M ⟶ M`
of the object, required to be a morphism of group objects, with the actual ring
axioms expressed as equalities of morphisms (`act 0` is the trivial morphism,
`act (a+b)` is the pointwise product, `act (a*b)` is the composite, `act 1` is
the identity).

For the Witt group scheme `W_n` over a perfect field `k` this is the actual
`W(k)`-module structure of truncated Witt vectors, which is what gives the
Dieudonné module of Va3 §5.2.2 its `W(k)`-module structure. -/
structure ModuleObj (Λ : Type w) [CommRing Λ] (M : C) [GrpObj M] [IsCommMonObj M] where
  /-- The endomorphism of `M` implementing the scalar `a`. -/
  act : Λ → (M ⟶ M)
  /-- Each scalar acts by a morphism of group objects. -/
  isMonHom : ∀ a, IsMonHom (act a)
  /-- `1` acts as the identity. -/
  act_one : act 1 = 𝟙 M
  /-- Multiplication of scalars is composition. -/
  act_mul : ∀ a b, act (a * b) = act a ≫ act b
  /-- `0` acts as the trivial morphism. -/
  act_zero : act 0 = 1
  /-- Addition of scalars is the pointwise product of morphisms. -/
  act_add : ∀ a b, act (a + b) = act a * act b

attribute [instance] ModuleObj.isMonHom

namespace ModuleObj

variable {Λ : Type w} [CommRing Λ] {M : C} [GrpObj M] [IsCommMonObj M]

end ModuleObj

/-- **The `Λ`-module of morphisms `X ⟶ M`**, where `M` is a commutative group
object with a `Λ`-module-object structure `A`.

The underlying additive group is the actual `Hom`-group of the cartesian
monoidal category (Mathlib's `CategoryTheory.MonObj.Hom.commGroup`), written
additively; the scalar action is post-composition with `A.act a`. -/
def HomModule {Λ : Type w} [CommRing Λ] {M : C} [GrpObj M] [IsCommMonObj M]
    (_A : ModuleObj Λ M) (X : C) : Type v :=
  Additive (X ⟶ M)

namespace HomModule

variable {Λ : Type w} [CommRing Λ] {M N : C} [GrpObj M] [IsCommMonObj M]
  [GrpObj N] [IsCommMonObj N] {A : ModuleObj Λ M} {B : ModuleObj Λ N} {X Y : C}

/-- A morphism `X ⟶ M` viewed as an element of the module `HomModule A X`. -/
def of (A : ModuleObj Λ M) (f : X ⟶ M) : HomModule A X := Additive.ofMul f

/-- An element of `HomModule A X` viewed as a morphism `X ⟶ M`. -/
def hom (x : HomModule A X) : X ⟶ M := Additive.toMul x

@[simp] theorem hom_of (f : X ⟶ M) : hom (of A f) = f := rfl
@[simp] theorem of_hom (x : HomModule A X) : of A (hom x) = x := rfl

theorem ext {x y : HomModule A X} (h : hom x = hom y) : x = y := h

instance : AddCommGroup (HomModule A X) :=
  inferInstanceAs (AddCommGroup (Additive (X ⟶ M)))

@[simp] theorem hom_zero : hom (0 : HomModule A X) = 1 := rfl

@[simp] theorem hom_add (x y : HomModule A X) : hom (x + y) = hom x * hom y := rfl

@[simp] theorem hom_neg (x : HomModule A X) : hom (-x) = (hom x)⁻¹ := rfl

instance : SMul Λ (HomModule A X) where
  smul a x := of A (hom x ≫ A.act a)

@[simp] theorem hom_smul (a : Λ) (x : HomModule A X) :
    hom (a • x) = hom x ≫ A.act a := rfl

instance : Module Λ (HomModule A X) where
  one_smul x := ext (by rw [hom_smul, A.act_one, Category.comp_id])
  mul_smul a b x := ext (by
    rw [hom_smul, hom_smul, hom_smul, Category.assoc, ← A.act_mul, mul_comm b a])
  smul_zero a := ext (by rw [hom_smul, hom_zero, MonObj.one_comp])
  smul_add a x y := ext (by rw [hom_smul, hom_add, hom_add, hom_smul, hom_smul,
    MonObj.mul_comp])
  add_smul a b x := ext (by
    rw [hom_smul, hom_add, hom_smul, hom_smul, A.act_add, MonObj.comp_mul])
  zero_smul x := ext (by rw [hom_smul, A.act_zero, MonObj.comp_one, hom_zero])

/-! ### Functoriality in the source object -/

/-- **Pre-composition** `HomModule A X → HomModule A Y` along `f : Y ⟶ X`;
it is `Λ`-linear.  This is the contravariant functoriality of the Dieudonné
realisation in the group scheme. -/
def precomp (A : ModuleObj Λ M) (f : Y ⟶ X) : HomModule A X →ₗ[Λ] HomModule A Y where
  toFun x := of A (f ≫ hom x)
  map_add' x y := ext (by rw [hom_of, hom_add, hom_add, hom_of, hom_of, MonObj.comp_mul])
  map_smul' a x := ext (by simp only [hom_of, hom_smul, RingHom.id_apply, Category.assoc])

@[simp] theorem precomp_apply (A : ModuleObj Λ M) (f : Y ⟶ X) (x : HomModule A X) :
    hom (precomp A f x) = f ≫ hom x := rfl

/-- Pre-composition along the identity is the identity. -/
theorem precomp_id (A : ModuleObj Λ M) (x : HomModule A X) :
    precomp A (𝟙 X) x = x := ext (by simp)

/-- Pre-composition is contravariantly functorial. -/
theorem precomp_comp (A : ModuleObj Λ M) {Z : C} (f : Y ⟶ X) (g : Z ⟶ Y)
    (x : HomModule A X) :
    precomp A g (precomp A f x) = precomp A (g ≫ f) x := ext (by simp)

/-! ### Functoriality in the coefficient object -/

/-- **Post-composition** `HomModule A X → HomModule B X` along a morphism of
group objects `g : M ⟶ N` which is `Λ`-equivariant; it is `Λ`-linear. -/
def postcomp (g : M ⟶ N) [IsMonHom g] (hg : ∀ a : Λ, A.act a ≫ g = g ≫ B.act a) :
    HomModule A X →ₗ[Λ] HomModule B X where
  toFun x := of B (hom x ≫ g)
  map_add' x y := ext (by rw [hom_of, hom_add, hom_add, hom_of, hom_of, MonObj.mul_comp])
  map_smul' a x := ext (by
    simp only [hom_of, hom_smul, RingHom.id_apply, Category.assoc, hg a])

@[simp] theorem postcomp_apply (g : M ⟶ N) [IsMonHom g]
    (hg : ∀ a : Λ, A.act a ≫ g = g ≫ B.act a) (x : HomModule A X) :
    hom (postcomp (B := B) g hg x) = hom x ≫ g := rfl

/-- **Semilinear post-composition.**  If `g : M ⟶ N` is a morphism of group
objects which intertwines the `Λ`-actions through a ring endomorphism `σ`
(`act a ≫ g = g ≫ act (σ a)`), then post-composition is `σ`-semilinear.

This is precisely the mechanism producing the `σ`-semilinear Frobenius `Φ_M`
of Va3 §5.2.2 on the Dieudonné module. -/
def postcompSemilinear (sigma : Λ →+* Λ) (g : M ⟶ N) [IsMonHom g]
    (hg : ∀ a : Λ, A.act a ≫ g = g ≫ B.act (sigma a)) :
    HomModule A X →ₛₗ[sigma] HomModule B X where
  toFun x := of B (hom x ≫ g)
  map_add' x y := ext (by rw [hom_of, hom_add, hom_add, hom_of, hom_of, MonObj.mul_comp])
  map_smul' a x := ext (by
    simp only [hom_of, hom_smul, Category.assoc, hg a])

@[simp] theorem postcompSemilinear_apply (sigma : Λ →+* Λ) (g : M ⟶ N) [IsMonHom g]
    (hg : ∀ a : Λ, A.act a ≫ g = g ≫ B.act (sigma a)) (x : HomModule A X) :
    hom (postcompSemilinear (B := B) sigma g hg x) = hom x ≫ g := rfl

/-- Pre-composition and post-composition commute. -/
theorem precomp_postcomp (g : M ⟶ N) [IsMonHom g]
    (hg : ∀ a : Λ, A.act a ≫ g = g ≫ B.act a) (f : Y ⟶ X) (x : HomModule A X) :
    postcomp (B := B) g hg (precomp A f x) = precomp B f (postcomp (B := B) g hg x) :=
  ext (by simp)

end HomModule

end Dieudonne
end Va3
