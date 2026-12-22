import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! The actual quasi-compact schematic-image map is SCHEMATICALLY dominant,
with no reducedness assumption on the source, target, or coefficient base. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]

theorem schematicImage_app_injective (U : f.image.Opens) :
    Function.Injective (f.toImage.app U) := by
  exact TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
    (F := f.image.sheaf) f.toImage.c U
    (fun x _ => f.stalkFunctor_toImage_injective x)

theorem schematicImage_ker_eq_bot : f.toImage.ker = ⊥ := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.Hom.ker_apply]
  simpa using! ((RingHom.injective_iff_ker_eq_bot (f.toImage.app U.1).hom).mp (schematicImage_app_injective f U.1))

theorem schematicImage_isSchemeTheoreticallyDominant :
    IsSchemeTheoreticallyDominant f.toImage :=
  ⟨schematicImage_ker_eq_bot f⟩

end VasiuICM
#print axioms VasiuICM.schematicImage_isSchemeTheoreticallyDominant
