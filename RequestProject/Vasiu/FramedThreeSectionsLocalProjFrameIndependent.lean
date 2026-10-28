import RequestProject.Vasiu.ProjFromGlobalSectionsUnitChart
import RequestProject.Vasiu.FramedProjectiveCoordinateTransition

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Different normalized sections used as frames give the same actual
projective morphism, by equality on a common degree-zero affine chart. -/
theorem framedThreeSectionsLocalProj_frame_independent
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (U : X.Opens) (η ζ : Γ(M,U)) (hη : IsFrameOn η U) (hζ : IsFrameOn ζ U)
    (j k : Fin 3) (hj : M.presheaf.map (homOfLE le_top).op (s j) = η)
    (hk : M.presheaf.map (homOfLE le_top).op (s k) = ζ) :
    framedThreeSectionsLocalProj p M s U η hη j hj =
      framedThreeSectionsLocalProj p M s U ζ hζ k hk := by
  let a := framedThreeSectionCoordinates M s U η hη
  let b := framedThreeSectionCoordinates M s U ζ hζ
  have hb : b k = 1 := framedThreeSectionCoordinates_normalized M s U ζ hζ k hk
  obtain ⟨c,hc,he⟩ := framedThreeSectionCoordinates_unit_transition M s U η ζ hη hζ
  have ha : IsUnit (a k) := by
    change IsUnit (framedThreeSectionCoordinates M s U η hη k)
    rw [he k]
    change IsUnit (c * b k)
    rw [hb,mul_one]
    exact hc
  have hbunit : IsUnit (b k) := by rw [hb]; exact isUnit_one
  change Proj.fromOfGlobalSections _ (MvPolynomial.eval₂Hom (U.ι ≫ p).appTop.hom a) _ =
    Proj.fromOfGlobalSections _ (MvPolynomial.eval₂Hom (U.ι ≫ p).appTop.hom b) _
  rw [fromOfGlobalSections_eq_homogeneousCoordinatesToProjViaChart _ _ a k ha,
    fromOfGlobalSections_eq_homogeneousCoordinatesToProjViaChart _ _ b k hbunit]
  exact (homogeneousCoordinatesToProjViaChart_rescale U.toScheme
    (U.ι ≫ p).appTop.hom b a k hbunit ha c he).symm

end VasiuICM
#print axioms VasiuICM.framedThreeSectionsLocalProj_frame_independent
