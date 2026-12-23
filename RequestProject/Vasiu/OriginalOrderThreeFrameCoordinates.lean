import RequestProject.Vasiu.OriginalDivisorTwoChartLocalProj
import RequestProject.Vasiu.OriginalDivisorEvalCoordinates

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

/-- Exact structural coefficient transport for an actual open chart. -/
theorem open_chart_structural_appTop {S X : Scheme.{u}} (p : X ⟶ S) (U : X.Opens) :
    (U.ι ≫ p).appTop =
      p.appLE ⊤ U (by simp) ≫ (openRestrictionCoefficientIso U).inv := by
  simp only [Scheme.Hom.comp_appTop,Scheme.Opens.ι_appTop,Scheme.Hom.appLE,
    openRestrictionCoefficientIso,Iso.trans_inv,Iso.symm_inv,
    Scheme.Opens.ι_appIso,Iso.refl_hom,Functor.mapIso_inv,Iso.op_inv,eqToIso.inv,
    Category.comp_id,Category.assoc,← Functor.map_comp]
  congr 1

namespace AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The effective unit has coordinate t^n in the dual of the SAME ideal frame. -/
theorem identityDivisor_unit_frameCoefficient (n : ℕ) (U : A.carrier.Opens)
    (t : Γ(A.carrier,U)) (ξ : Γ((A.one.ker ^ n).toModules,U))
    (hξ : Hom.app (A.one.ker ^ n).toModulesι U ξ = t^n) :
    A.identityDivisorFrameCoefficient n U ξ
      (Hom.app (A.unitToIdentityDivisor n) U (1 : Γ(A.carrier,U))) = t^n := by
  change (show Γ(A.carrier,U) from localHomEval
    (Hom.app (unitToLocalHom (A.one.ker ^ n).toModulesι) U (1 : Γ(A.carrier,U))) ξ) = t^n
  rw [unitToLocalHom_app_one_eval]
  exact hξ

/-- Native pushforward order-map sections restrict to the original sheaf map. -/
theorem identityDivisorBaseOrderMap_restrict {m n : ℕ} (h : m ≤ n)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤)) (U : A.carrier.Opens) :
    (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op
      (A.identityDivisorBaseOrderMap h x : Γ(A.identityDivisorModule n,⊤)) =
    Hom.app (A.identityDivisorOrderMap h) U
      ((A.identityDivisorModule m).presheaf.map (homOfLE le_top).op
        (x : Γ(A.identityDivisorModule m,⊤))) := by
  exact (ConcreteCategory.congr_hom
    ((Hom.mapPresheaf (A.identityDivisorOrderMap h)).naturality
      (homOfLE (show U ≤ ⊤ from le_top)).op)
      (x : Γ(A.identityDivisorModule m,⊤))).symm

/-- The actual three projective coordinate functions in the dual ξ3 frame
are transported t³, t·evalξ2(x), evalξ3(y). All scalar transport is explicit. -/
theorem identityDivisor_orderThree_dualFrame_coordinates
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ξ2 : Γ((A.one.ker ^ 2).toModules,U.1))
    (ξ3 : Γ((A.one.ker ^ 3).toModules,U.1)) (hξ3 : IsFrameOn ξ3 U.1)
    (he2 : Hom.app (A.one.ker ^ 2).toModulesι U.1 ξ2 = t^2)
    (he3 : Hom.app (A.one.ker ^ 3).toModulesι U.1 ξ3 = t^3)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)) :
    let a := framedThreeSectionCoordinates (A.identityDivisorModule 3)
      (A.identityDivisorOrderThreeSections x y) U.1
      (dualFrame ξ3 hξ3) (isFrameOn_dualFrame ξ3 hξ3)
    let σ := (openRestrictionCoefficientIso U.1).inv.hom
    let cx := A.identityDivisorFrameCoefficient 2 U.1 ξ2
      ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op
        (x : Γ(A.identityDivisorModule 2,⊤)))
    let cy := A.identityDivisorFrameCoefficient 3 U.1 ξ3
      ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op
        (y : Γ(A.identityDivisorModule 3,⊤)))
    a 0 = σ (t^3) ∧ a 1 = σ (t * cx) ∧ a 2 = σ cy := by
  dsimp only
  have h0 : (A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op
      (A.identityDivisorOrderThreeSections x y 0) =
      Hom.app (A.unitToIdentityDivisor 3) U.1 (1 : Γ(A.carrier,U.1)) := by
    simpa only [identityDivisorOrderThreeSections,if_pos rfl] using!
      A.identityDivisor_unit_global_restrict 3 U.1
  have h1 : (A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op
      (A.identityDivisorOrderThreeSections x y 1) =
      Hom.app (A.identityDivisorOrderMap (show 2 ≤ 3 by decide)) U.1
        ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op
          (x : Γ(A.identityDivisorModule 2,⊤))) := by
    simpa only [identityDivisorOrderThreeSections,if_neg (by decide : (1 : Fin 3) ≠ 0),
      if_pos rfl] using! A.identityDivisorBaseOrderMap_restrict (show 2 ≤ 3 by decide) x U.1
  have h2 : A.identityDivisorOrderThreeSections x y 2 =
      (y : Γ(A.identityDivisorModule 3,⊤)) := by
    simp only [identityDivisorOrderThreeSections,if_neg (by decide : (2 : Fin 3) ≠ 0),
      if_neg (by decide : (2 : Fin 3) ≠ 1)]
  constructor
  · unfold framedThreeSectionCoordinates
    rw [h0]
    apply congrArg (openRestrictionCoefficientIso U.1).inv.hom
    exact (A.identityDivisorFrameCoefficient_eq_dualFrameCoordinate 3 U.1 ξ3 hξ3 _).symm.trans
      (A.identityDivisor_unit_frameCoefficient 3 U.1 t ξ3 he3)
  constructor
  · unfold framedThreeSectionCoordinates
    rw [h1]
    apply congrArg (openRestrictionCoefficientIso U.1).inv.hom
    exact (A.identityDivisorFrameCoefficient_eq_dualFrameCoordinate 3 U.1 ξ3 hξ3 _).symm.trans
      (A.identityDivisor_adjacent_eval_frame 2 U t ξ2 ξ3 he2 he3 _)
  · unfold framedThreeSectionCoordinates
    rw [h2]
    exact congrArg (openRestrictionCoefficientIso U.1).inv.hom
      (A.identityDivisorFrameCoefficient_eq_dualFrameCoordinate 3 U.1 ξ3 hξ3 _).symm

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.open_chart_structural_appTop
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderThree_dualFrame_coordinates
