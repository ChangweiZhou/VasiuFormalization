import Mathlib
import RequestProject.Crystalline.PDThickeningExamples

/-!
# Crystals of modules on the crystalline test category

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 5.2.2: "`(M, Φ_M, ∇)` is the evaluation at the thickening ... of the
  Frobenius crystal over `V/pV` defined by taking the dual of the Lie algebra
  of the universal vector extension of the abelian scheme `A`".  A crystal is
  thus exactly the assignment, to each PD thickening of the test category, of a
  module over the thickening ring, together with compatible base change
  isomorphisms along morphisms of thickenings.
* Va3 5.2.4, 5.3.x and 5.4.1 e) use these evaluations and their compatibilities.

This file defines only the *target shell*: the notion `CrystalOfModules` of a
module-valued functor with base change on the crystalline test category built
in `PDThickening.lean`.  No claim is made here that any group scheme, abelian
scheme or `p`-divisible group possesses such a crystal — that is the subject of
the next round (M-CRYS 4).

The base change ("cartesian") condition is stated by its universal property,
which is exactly the statement that the canonical map
`Y.T ⊗_{X.T} M(X) → M(Y)` is an isomorphism, but avoids carrying tensor
products of modules over varying rings.

As an example, the *structure crystal* `X ↦ X.T` is constructed and its base
change property is proved.
-/

universe u v

namespace Va3
namespace Crystalline

open CategoryTheory DividedPowers

variable {Λ : Type u} [CommRing Λ] {I : Ideal Λ} (γ : DividedPowers I)

/-- **A crystal of modules on the crystalline test category over `(Λ, I, γ)`.**

The data are actual:

* a module `obj X` over the ring `X.T` of each PD thickening `X`;
* for every morphism `f : X ⟶ Y` of PD thickenings an actual `f.mapT`-semilinear
  map `map f : obj X → obj Y`;
* functoriality (`map_id`, `map_comp`), i.e. the cocycle/identity conditions;
* the base change ("cartesian") condition `isBaseChange`: `map f` exhibits
  `obj Y` as the base change of `obj X` along `f.mapT`, stated by the universal
  property of the base change.

This is the mathematical target category of M-CRYS 4. -/
structure CrystalOfModules where
  /-- the module attached to a PD thickening -/
  obj : PDThickening Λ I γ → Type v
  [addCommGroup : ∀ X, AddCommGroup (obj X)]
  [module : ∀ X, Module X.T (obj X)]
  /-- the semilinear transition map attached to a morphism of thickenings -/
  map : ∀ {X Y : PDThickening Λ I γ} (f : X ⟶ Y), obj X →ₛₗ[f.mapT] obj Y
  /-- identity compatibility -/
  map_id : ∀ (X : PDThickening Λ I γ) (x : obj X), map (𝟙 X) x = x
  /-- cocycle compatibility -/
  map_comp : ∀ {X Y Z : PDThickening Λ I γ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj X),
    map (f ≫ g) x = map g (map f x)
  /-- the base change isomorphism, in the form of its universal property -/
  isBaseChange : ∀ {X Y : PDThickening Λ I γ} (f : X ⟶ Y) (P : Type v)
    [AddCommGroup P] [Module Y.T P] (u : obj X →ₛₗ[f.mapT] P),
    ∃! h : obj Y →ₗ[Y.T] P, ∀ x, h (map f x) = u x

namespace CrystalOfModules

attribute [instance] CrystalOfModules.addCommGroup CrystalOfModules.module

end CrystalOfModules

section StructureCrystal

/-- A ring homomorphism, viewed as a semilinear map. -/
def _root_.RingHom.toSemilinearMapSelf {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : R →ₛₗ[f] S where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by simp [smul_eq_mul]

/-- **The structure crystal** `X ↦ X.T`: to each PD thickening it assigns the
thickening ring itself, and to each morphism the underlying ring map.

Its base change property holds: `Y.T` is the base change of `X.T` along
`f.mapT`.  This is the simplest non-vacuous crystal on the crystalline test
category, and shows that `CrystalOfModules` is not an empty notion. -/
def structureCrystal : CrystalOfModules.{u, u} γ where
  obj X := X.T
  map f := f.mapT.toSemilinearMapSelf
  map_id X x := rfl
  map_comp f g x := rfl
  isBaseChange := by
    intro X Y f P _ _ u
    refine ⟨{ toFun := fun y => y • u 1
              map_add' := fun y z => by simp [add_smul]
              map_smul' := fun c y => by simp [mul_smul] }, ?_, ?_⟩
    · intro x
      show f.mapT x • u 1 = u x
      rw [← u.map_smulₛₗ x 1]
      simp
    · intro h hh
      apply LinearMap.ext
      intro y
      have h1 : h 1 = u 1 := by
        have h2 := hh 1
        rwa [show (f.mapT.toSemilinearMapSelf 1 : Y.T) = 1 from map_one f.mapT] at h2
      calc h y = h (y • 1) := by rw [smul_eq_mul, mul_one]
        _ = y • h 1 := by rw [map_smul]
        _ = y • u 1 := by rw [h1]

end StructureCrystal

end Crystalline
end Va3
