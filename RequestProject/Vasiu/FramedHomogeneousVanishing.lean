import RequestProject.Vasiu.FramedProjectiveCoordinateTransition
import RequestProject.Vasiu.HomogeneousCoordinateRescaling

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Vanishing of a homogeneous equation on the actual coordinates of three
global sections does not depend on the genuine local frame. -/
theorem framedThreeSectionCoordinates_homogeneous_vanishing
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (U : X.Opens) (η ζ : Γ(M,U)) (hη : IsFrameOn η U) (hζ : IsFrameOn ζ U)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (n : ℕ) (hF : F.IsHomogeneous n)
    (hz : MvPolynomial.eval₂Hom (U.ι ≫ p).appTop.hom
      (framedThreeSectionCoordinates M s U ζ hζ) F = 0) :
    MvPolynomial.eval₂Hom (U.ι ≫ p).appTop.hom
      (framedThreeSectionCoordinates M s U η hη) F = 0 := by
  obtain ⟨c,hc,he⟩ := framedThreeSectionCoordinates_unit_transition M s U η ζ hη hζ
  have ha : framedThreeSectionCoordinates M s U η hη =
      fun i => c * framedThreeSectionCoordinates M s U ζ hζ i := funext he
  rw [ha,homogeneous_eval_rescale _ _ c F n hF,hz,mul_zero]

end VasiuICM
#print axioms VasiuICM.framedThreeSectionCoordinates_homogeneous_vanishing
