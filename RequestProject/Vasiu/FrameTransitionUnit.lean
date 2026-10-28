import RequestProject.Vasiu.ModuleFramePrincipalParts
import RequestProject.Vasiu.FramedSectionBasis

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Coordinates in two actual frames differ by multiplication by the
coordinate of the second frame in the first. All scalars are Γ(X,U). -/
theorem frame_coordinates_transition
    {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (η ζ : Γ(M,U)) (hη : IsFrameOn η U) (hζ : IsFrameOn ζ U)
    (s : Γ(M,U)) :
    (frameSelfEquiv η hη).symm s =
      (frameSelfEquiv η hη).symm ζ * (frameSelfEquiv ζ hζ).symm s := by
  let eη := frameSelfEquiv η hη
  let eζ := frameSelfEquiv ζ hζ
  have h := congrArg eη.symm (eζ.apply_symm_apply s)
  change eη.symm ((eζ.symm s) • ζ) = eη.symm s at h
  rw [_root_.map_smul,smul_eq_mul] at h
  exact h.symm.trans (mul_comm _ _)

/-- The transition coefficient between genuine frames is a unit; no
nontriviality, domain, reducedness or regularity assumption is required. -/
theorem isUnit_frame_transition
    {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (η ζ : Γ(M,U)) (hη : IsFrameOn η U) (hζ : IsFrameOn ζ U) :
    IsUnit ((frameSelfEquiv η hη).symm ζ) := by
  have hself : (frameSelfEquiv η hη).symm η = 1 := by
    apply (frameSelfEquiv η hη).injective
    rw [LinearEquiv.apply_symm_apply]
    change η = (1 : Γ(X,U)) • η
    exact (one_smul _ _).symm
  have h := frame_coordinates_transition η ζ hη hζ η
  rw [hself] at h
  apply isUnit_iff_exists_inv'.mpr
  exact ⟨(frameSelfEquiv ζ hζ).symm η,(mul_comm _ _).trans h.symm⟩

/-- Restrict two genuine chart frames to an arbitrary common subopen.
Their actual common-open coordinates have a unit transition. -/
theorem restricted_frames_unit_transition
    {X : Scheme.{u}} {M : X.Modules} {U V : X.Opens}
    (η : Γ(M,U)) (ζ : Γ(M,V)) (hη : IsFrameOn η U) (hζ : IsFrameOn ζ V)
    (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) :
    let ηW := M.presheaf.map (homOfLE hWU).op η
    let ζW := M.presheaf.map (homOfLE hWV).op ζ
    let hηW := (hη.map (homOfLE hWU)).mono hWU
    let hζW := (hζ.map (homOfLE hWV)).mono hWV
    IsUnit ((frameSelfEquiv ηW hηW).symm ζW) ∧
      ∀ s : Γ(M,W), (frameSelfEquiv ηW hηW).symm s =
        (frameSelfEquiv ηW hηW).symm ζW * (frameSelfEquiv ζW hζW).symm s := by
  dsimp only
  exact ⟨isUnit_frame_transition _ _ ((hη.map (homOfLE hWU)).mono hWU)
    ((hζ.map (homOfLE hWV)).mono hWV), fun s => frame_coordinates_transition _ _
    ((hη.map (homOfLE hWU)).mono hWU) ((hζ.map (homOfLE hWV)).mono hWV) s⟩

end VasiuICM
#print axioms VasiuICM.isUnit_frame_transition
#print axioms VasiuICM.restricted_frames_unit_transition
