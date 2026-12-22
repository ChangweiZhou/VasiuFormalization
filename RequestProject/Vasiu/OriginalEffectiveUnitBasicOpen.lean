import RequestProject.Vasiu.OriginalIdentityComplementFractions
import RequestProject.Vasiu.OriginalOrderThreeFrameCoordinates
import RequestProject.Vasiu.FrameTransitionUnit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Exact coefficient-ring transport preserves the actual open image of a
basic open. This is equality of opens of X, not an unidentified ring action. -/
theorem openRestrictionCoefficientIso_basicOpen_image
    {X : Scheme.{u}} (W : X.Opens) (c : Γ(X,W)) :
    W.ι ''ᵁ W.toScheme.basicOpen ((openRestrictionCoefficientIso W).inv c) =
      X.basicOpen c := by
  rw [Scheme.image_basicOpen]
  have hh := congrArg (fun a : Γ(X,W) => X.basicOpen a)
    (Iso.inv_hom_id_apply (openRestrictionCoefficientIso W) c)
  simpa only [openRestrictionCoefficientIso,Iso.trans_hom,Iso.symm_hom,
    CommRingCat.comp_apply,Functor.mapIso_hom,Iso.op_hom,Scheme.basicOpen_res_eq] using hh

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- In ANY actual frame on a subopen of the shared Cartier chart, the
positive-order effective-unit coordinate is invertible exactly off identity. -/
theorem identityDivisor_effectiveUnit_coordinate_basicOpen
    (n : ℕ) (hn : 0 < n) (U : A.carrier.affineOpens)
    (t : Γ(A.carrier,U.1)) (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : Γ((A.one.ker ^ n).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (he : Hom.app (A.one.ker ^ n).toModulesι U.1 ξ = t^n)
    (W : A.carrier.Opens) (hWU : W ≤ U.1)
    (η : Γ(A.identityDivisorModule n,W)) (hη : IsFrameOn η W) :
    A.carrier.basicOpen ((frameSelfEquiv η hη).symm
      (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)))) =
      W ⊓ A.identityComplement := by
  let M := A.identityDivisorModule n
  let ζ : Γ(M,U.1) := dualFrame ξ hξ
  let ζW : Γ(M,W) := M.presheaf.map (homOfLE hWU).op ζ
  have hζW : IsFrameOn ζW W :=
    ((isFrameOn_dualFrame ξ hξ).map (homOfLE hWU)).mono hWU
  have hu : Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1)) = t^n • ζ := by
    apply dual_eval_frame_injective ξ hξ
    change A.identityDivisorFrameCoefficient n U.1 ξ
      (Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1))) =
      (show Γ(A.carrier,U.1) from localHomEval (t^n • ζ) ξ)
    rw [A.identityDivisor_unit_frameCoefficient n U.1 t ξ he,
      localHomEval_smul,dualFrame_eval_frame]
    change t^n = t^n * (1 : Γ(A.carrier,U.1))
    exact (mul_one _).symm
  have huW : Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)) =
      (A.carrier.presheaf.map (homOfLE hWU).op t)^n • ζW := by
    have hh := congrArg (M.presheaf.map (homOfLE hWU).op) hu
    have hr := ConcreteCategory.congr_hom
      ((Hom.mapPresheaf (A.unitToIdentityDivisor n)).naturality (homOfLE hWU).op)
      (1 : Γ(A.carrier,U.1))
    change Hom.app (A.unitToIdentityDivisor n) W
      (A.carrier.presheaf.map (homOfLE hWU).op (1 : Γ(A.carrier,U.1))) =
      M.presheaf.map (homOfLE hWU).op
        (Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1))) at hr
    have hr' : M.presheaf.map (homOfLE hWU).op
        (Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1))) =
        Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)) := by
      simpa only [map_one] using! hr.symm
    rw [hr',M.map_smul,map_pow] at hh
    exact hh
  rw [huW,_root_.map_smul,smul_eq_mul,A.carrier.basicOpen_mul,
    A.carrier.basicOpen_pow _ hn,
    A.carrier.basicOpen_of_isUnit (isUnit_frame_transition η ζW hη hζW),
    A.carrier.basicOpen_res]
  rw [← A.identityComplement_inter_eq_basicOpen U t hI]
  calc
    _ = (W ⊓ U.1) ⊓ A.identityComplement := by ac_rfl
    _ = W ⊓ A.identityComplement := by rw [inf_eq_left.mpr hWU]

/-- The normalized local projective map's zero-coordinate open has the
literal original complement intersection as its image in the carrier. -/
theorem identityDivisor_orderThree_localProj_zero_open_image
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : Γ((A.one.ker ^ (3 : ℕ)).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (he : Hom.app (A.one.ker ^ (3 : ℕ)).toModulesι U.1 ξ = t^3)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (W : A.carrier.Opens) (hWU : W ≤ U.1)
    (η : Γ(A.identityDivisorModule 3,W)) (hη : IsFrameOn η W)
    (j : Fin 3) (hj : (A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op
      (A.identityDivisorOrderThreeSections x y j) = η) :
    W.ι ''ᵁ (framedThreeSectionsLocalProj A.hom (A.identityDivisorModule 3)
      (A.identityDivisorOrderThreeSections x y) W η hη j hj ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
          (MvPolynomial.X (0 : Fin 3))) = W ⊓ A.identityComplement := by
  rw [framedThreeSectionsLocalProj_preimage_basicOpen]
  unfold framedThreeSectionCoordinates
  rw [openRestrictionCoefficientIso_basicOpen_image]
  have h0 : (A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op
      (A.identityDivisorOrderThreeSections x y 0) =
      Hom.app (A.unitToIdentityDivisor 3) W (1 : Γ(A.carrier,W)) := by
    simpa only [identityDivisorOrderThreeSections,if_pos rfl] using!
      A.identityDivisor_unit_global_restrict 3 W
  rw [h0]
  exact A.identityDivisor_effectiveUnit_coordinate_basicOpen 3 (by decide) U t hI ξ hξ he W hWU η hη

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_effectiveUnit_coordinate_basicOpen
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderThree_localProj_zero_open_image
