import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.FunctionField

/-! A quasi-compact dominant map of integral schemes is injective on every
actual local ring map. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem stalkMap_injective_of_dominant_integral
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] [QuasiCompact f] (x : X) :
    Function.Injective (f.stalkMap x) := by
  letI : IsSchemeTheoreticallyDominant f := .of_isDominant f
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  apply hU.stalkMap_injective f x hx
  intro s hs
  rw [f.germ_stalkMap_apply] at hs
  have he : f.app U s = 0 := germ_injective_of_isIntegral X x hx
    (hs.trans (map_zero (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom).symm)
  have hz : s = 0 := f.app_injective U
    (he.trans (map_zero (f.app U).hom).symm)
  rw [hz, map_zero]

#print axioms stalkMap_injective_of_dominant_integral
end VasiuICM.RationalExtension
