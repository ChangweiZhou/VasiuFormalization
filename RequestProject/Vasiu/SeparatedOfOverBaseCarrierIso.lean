import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Separatedness transfers through an actual carrier isomorphism over the
same base. No geometry of an independently defined target is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem isSeparated_of_overBase_carrierIso
    {S X Y : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    [IsSeparated p] (e : X ≅ Y) (h : e.hom ≫ q = p) : IsSeparated q := by
  have hq : q = e.inv ≫ p := by
    rw [← h,← Category.assoc,e.inv_hom_id,Category.id_comp]
  rw [hq]
  infer_instance

end VasiuICM
#print axioms VasiuICM.isSeparated_of_overBase_carrierIso
