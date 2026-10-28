import RequestProject.Vasiu.OriginalPrincipalPartsOpenSections

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

/-- Exact open-scheme coefficient transport commutes with literal restriction.
This identifies the scalar rings used by the local projective coordinates. -/
theorem openRestrictionCoefficientIso_inv_naturality
    {X : Scheme.{u}} {U W : X.Opens} (h : W ≤ U) :
    (openRestrictionCoefficientIso U).inv ≫ (X.homOfLE h).appTop =
      X.presheaf.map (homOfLE h).op ≫ (openRestrictionCoefficientIso W).inv := by
  simp only [openRestrictionCoefficientIso,Iso.trans_inv,Iso.symm_inv,
    Scheme.Opens.ι_appIso,Iso.refl_hom,Functor.mapIso_inv,Iso.op_inv,eqToIso.inv,
    Category.comp_id,Scheme.homOfLE_appTop,← Functor.map_comp]
  congr 1

end VasiuICM
#print axioms VasiuICM.openRestrictionCoefficientIso_inv_naturality
