import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Endomorphism

/-! A literal contravariant group of endomorphisms preserving a specified
base map yields native automorphisms over that base. -/
noncomputable section
universe u v w
open CategoryTheory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {G : Type w} [Group G]
  {X S : C} (r : X ⟶ S) (f : G → (X ⟶ X))
  (h1 : f 1 = 𝟙 X) (hmul : ∀ g h, f (g*h) = f h ≫ f g)
  (hover : ∀ g, f g ≫ r = r)

def groundIsoOfContravariantMaps (g : G) : X ≅ X where
  hom := f g
  inv := f g⁻¹
  hom_inv_id := by rw [← hmul, inv_mul_cancel, h1]
  inv_hom_id := by rw [← hmul, mul_inv_cancel, h1]

def groundActionOfContravariantMaps : G →* Aut (Over.mk r) where
  -- Mathlib Dec 2026: `Aut` is a structure wrapping the isomorphism.
  toFun g := .of (Over.isoMk (groundIsoOfContravariantMaps f h1 hmul g) (hover g))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    exact h1
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    exact hmul g h

@[simp] theorem groundActionOfContravariantMaps_hom (g : G) :
    (groundActionOfContravariantMaps r f h1 hmul hover g).asIso.hom.left = f g := rfl

@[simp] theorem groundActionOfContravariantMaps_inv (g : G) :
    (groundActionOfContravariantMaps r f h1 hmul hover g).asIso.inv.left = f g⁻¹ := rfl

end VasiuICM
#print axioms VasiuICM.groundActionOfContravariantMaps
