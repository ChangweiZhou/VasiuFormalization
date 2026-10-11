import RequestProject.Vasiu.ModuleOpenRestrictionTop

/-! # The open-section comparison respects the original scalar action -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Scalar compatibility uses the actual top-open ring isomorphism. -/
theorem openRestrictionTopEquiv_smul (M : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(M, U)) :
    openRestrictionTopEquiv M U (r • s) =
      U.topIso.inv r • openRestrictionTopEquiv M U s := by
  change M.presheaf.map (eqToHom U.ι_image_top).op (r • s) =
    (U.ι.appIso ⊤).inv (U.topIso.inv r) •
      M.presheaf.map (eqToHom U.ι_image_top).op s
  rw [Scheme.Opens.ι_appIso]
  exact M.map_smul (eqToHom U.ι_image_top) r s

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.openRestrictionTopEquiv_smul
