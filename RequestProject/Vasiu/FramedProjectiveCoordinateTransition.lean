import RequestProject.Vasiu.FramedThreeSectionsLocalProj
import RequestProject.Vasiu.FrameTransitionUnit

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Actual open-scheme projective coordinates in two genuine frames are
related by one common unit, transported through the original coefficient iso. -/
theorem framedThreeSectionCoordinates_unit_transition
    {X : Scheme.{u}} (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (U : X.Opens) (η ζ : Γ(M,U)) (hη : IsFrameOn η U) (hζ : IsFrameOn ζ U) :
    ∃ c : Γ(U.toScheme,⊤), IsUnit c ∧ ∀ i,
      framedThreeSectionCoordinates M s U η hη i =
        c * framedThreeSectionCoordinates M s U ζ hζ i := by
  refine ⟨(openRestrictionCoefficientIso U).inv.hom
    ((frameSelfEquiv η hη).symm ζ),
    (isUnit_frame_transition η ζ hη hζ).map _, ?_⟩
  intro i
  unfold framedThreeSectionCoordinates
  rw [frame_coordinates_transition η ζ hη hζ, map_mul]

end VasiuICM
#print axioms VasiuICM.framedThreeSectionCoordinates_unit_transition
