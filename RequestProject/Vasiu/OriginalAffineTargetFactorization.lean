import RequestProject.Vasiu.OriginalStructuralSheafConstants

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual affine-target factorization for the original abelian family.
This retains the entire structure-sheaf map, including nilpotents. It is a
rigidity prerequisite, not a full arbitrary-target rigidity theorem. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem affineTarget_factor_through_identity
    {Y : Scheme.{u}} [IsAffine Y] (h : A.carrier ⟶ Y) :
    h = A.hom ≫ A.one ≫ h := by
  letI : IsIso A.hom.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (A.app_bijective_of_arbitrary_base ⊤)
  have hleft : A.hom.appTop ≫ A.one.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop,A.one_hom,Scheme.Hom.id_appTop]
  have hright : A.one.appTop ≫ A.hom.appTop = 𝟙 _ := by
    apply (cancel_epi A.hom.appTop).1
    simp only [← Category.assoc,hleft,Category.id_comp,Category.comp_id]
  apply AlgebraicGeometry.ext_of_isAffine
  simp only [Scheme.Hom.comp_appTop,Category.assoc,hright,Category.comp_id]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineTarget_factor_through_identity
