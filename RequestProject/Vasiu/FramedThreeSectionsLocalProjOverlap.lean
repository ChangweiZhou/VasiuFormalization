import RequestProject.Vasiu.FramedThreeSectionsLocalProjRestriction
import RequestProject.Vasiu.FramedThreeSectionsLocalProjFrameIndependent

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual local projective maps of the same three global sections agree
as scheme morphisms on every common subopen, even with different frames. -/
theorem framedThreeSectionsLocalProj_overlap
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (U V W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V)
    (η : Γ(M,U)) (ζ : Γ(M,V)) (hη : IsFrameOn η U) (hζ : IsFrameOn ζ V)
    (j k : Fin 3) (hj : M.presheaf.map (homOfLE le_top).op (s j) = η)
    (hk : M.presheaf.map (homOfLE le_top).op (s k) = ζ) :
    X.homOfLE hWU ≫ framedThreeSectionsLocalProj p M s U η hη j hj =
      X.homOfLE hWV ≫ framedThreeSectionsLocalProj p M s V ζ hζ k hk := by
  rw [framedThreeSectionsLocalProj_restrict,framedThreeSectionsLocalProj_restrict]
  exact framedThreeSectionsLocalProj_frame_independent p M s W _ _ _ _ j k _ _

end VasiuICM
#print axioms VasiuICM.framedThreeSectionsLocalProj_overlap
