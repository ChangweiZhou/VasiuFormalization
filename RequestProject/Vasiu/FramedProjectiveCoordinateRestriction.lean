import RequestProject.Vasiu.FramedThreeSectionsLocalProj
import RequestProject.Vasiu.OpenCoefficientRestrictionNaturality
import RequestProject.Vasiu.ModuleLocalHomGluing

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Actual frame coefficients of a global section commute with restriction. -/
theorem frameCoefficient_global_restrict {X : Scheme.{u}} (M : X.Modules)
    {U W : X.Opens} (h : W ≤ U) (η : Γ(M,U)) (hη : IsFrameOn η U)
    (s : Γ(M,⊤)) :
    X.presheaf.map (homOfLE h).op
      ((frameSelfEquiv η hη).symm (M.presheaf.map (homOfLE le_top).op s)) =
    (frameSelfEquiv (M.presheaf.map (homOfLE h).op η)
      ((hη.map (homOfLE h)).mono h)).symm
        (M.presheaf.map (homOfLE le_top).op s) := by
  let e := frameSelfEquiv η hη
  let eW := frameSelfEquiv (M.presheaf.map (homOfLE h).op η)
    ((hη.map (homOfLE h)).mono h)
  apply eW.injective
  rw [LinearEquiv.apply_symm_apply]
  have hh := congrArg (M.presheaf.map (homOfLE h).op)
    (e.apply_symm_apply (M.presheaf.map (homOfLE le_top).op s))
  change M.presheaf.map (homOfLE h).op
    ((e.symm (M.presheaf.map (homOfLE le_top).op s)) • η) = _ at hh
  rw [M.map_smul] at hh
  exact hh.trans (ModuleLocalGlue.res_comp M h le_top s)

/-- The exact open-scheme rings of the projective coordinates respect the
actual open-inclusion appTop map, not an identified replacement scalar ring. -/
theorem framedThreeSectionCoordinates_restrict {X : Scheme.{u}} (M : X.Modules)
    (s : Fin 3 → Γ(M,⊤)) {U W : X.Opens} (h : W ≤ U)
    (η : Γ(M,U)) (hη : IsFrameOn η U) (i : Fin 3) :
    (X.homOfLE h).appTop (framedThreeSectionCoordinates M s U η hη i) =
      framedThreeSectionCoordinates M s W (M.presheaf.map (homOfLE h).op η)
        ((hη.map (homOfLE h)).mono h) i := by
  have he := ConcreteCategory.congr_hom (openRestrictionCoefficientIso_inv_naturality h)
    ((frameSelfEquiv η hη).symm (M.presheaf.map (homOfLE le_top).op (s i)))
  change (X.homOfLE h).appTop (framedThreeSectionCoordinates M s U η hη i) =
    (openRestrictionCoefficientIso W).inv.hom
      (X.presheaf.map (homOfLE h).op
        ((frameSelfEquiv η hη).symm (M.presheaf.map (homOfLE le_top).op (s i)))) at he
  rw [frameCoefficient_global_restrict M h η hη] at he
  exact he

end VasiuICM
#print axioms VasiuICM.framedThreeSectionCoordinates_restrict
