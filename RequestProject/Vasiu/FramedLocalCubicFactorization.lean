import RequestProject.Vasiu.FramedPolynomialRestriction
import RequestProject.Vasiu.FramedHomogeneousVanishing
import RequestProject.Vasiu.NativeProjCubicChartFactorization

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homogeneous vanishing in one actual frame on U produces a literal cubic
quotient-chart factorization for a normalized-section frame on any W⊆U. -/
theorem framedThreeSectionsLocalProj_factors_cubic_on_subopen
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    {U W : X.Opens} (h : W ≤ U) (ζ : Γ(M,U)) (hζ : IsFrameOn ζ U)
    (η : Γ(M,W)) (hη : IsFrameOn η W) (j : Fin 3)
    (hj : M.presheaf.map (homOfLE le_top).op (s j) = η)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom (U.ι ≫ p).appTop.hom
      (framedThreeSectionCoordinates M s U ζ hζ) F = 0) :
    ∃ φ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)),
      φ ≫ homogeneousCubicChartToBasicOpen F hF j ≫
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
          (MvPolynomial.X j)).ι = framedThreeSectionsLocalProj p M s W η hη j hj := by
  have hw : MvPolynomial.eval₂Hom (W.ι ≫ p).appTop.hom
      (framedThreeSectionCoordinates M s W (M.presheaf.map (homOfLE h).op ζ)
        ((hζ.map (homOfLE h)).mono h)) F = 0 := by
    rw [← framedThreeSectionCoordinates_polynomial_restrict p M s h ζ hζ F,hz,map_zero]
  have hh := framedThreeSectionCoordinates_homogeneous_vanishing p M s W η
    (M.presheaf.map (homOfLE h).op ζ) hη ((hζ.map (homOfLE h)).mono h) F 3 hF hw
  exact threeCoordinatesToProj_factors_cubic_chart W.toScheme (W.ι ≫ p).appTop.hom
    (framedThreeSectionCoordinates M s W η hη) j
    (framedThreeSectionCoordinates_normalized M s W η hη j hj) F hF hh

end VasiuICM
#print axioms VasiuICM.framedThreeSectionsLocalProj_factors_cubic_on_subopen
