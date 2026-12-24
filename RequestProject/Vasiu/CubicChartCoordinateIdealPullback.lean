import RequestProject.Vasiu.HomogeneousCubicChartCoordinateReadback

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Literal ideal of the two normalized coordinates at the cubic identity. -/
def homogeneousCubicIdentityChartIdeal {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) :
    Ideal (HomogeneousCubicChartRing F hF 2) :=
  Ideal.span {homogeneousCubicChartCoordinate F hF 2 1,
    homogeneousCubicChartCoordinate F hF 2 0}

/-- Actual quotient-ring to original carrier-section ring map. Both native
ΓSpec and open-scheme coefficient transports are explicit. -/
def cubicChartOriginalSectionMap {R : Type u} [CommRing R] {X : Scheme.{u}}
    (W : X.Opens) (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)
    (ψ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j))) :
    HomogeneousCubicChartRing F hF j →+* Γ(X,W) :=
  ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))).inv ≫
    ψ.appTop ≫ (openRestrictionCoefficientIso W).hom).hom

/-- The pulled TARGET coordinate ideal is exactly the ideal of the actual
source frame coordinates. This is ideal equality, not equality of supports. -/
theorem framedCubicChart_factor_map_identityIdeal
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (W : X.Opens) (η : Γ(M,W)) (hη : IsFrameOn η W)
    (hj : M.presheaf.map (homOfLE le_top).op (s 2) = η)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom (W.ι ≫ p).appTop.hom
      (framedThreeSectionCoordinates M s W η hη) F = 0)
    (ψ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 2)))
    (hψ : ψ ≫ homogeneousCubicChartToBasicOpen F hF 2 ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
        (MvPolynomial.X (2 : Fin 3))).ι =
      framedThreeSectionsLocalProj p M s W η hη 2 hj) :
    (homogeneousCubicIdentityChartIdeal F hF).map
      (cubicChartOriginalSectionMap W F hF 2 ψ) =
      Ideal.span { (frameSelfEquiv η hη).symm (M.presheaf.map (homOfLE le_top).op (s 1)),
        (frameSelfEquiv η hη).symm (M.presheaf.map (homOfLE le_top).op (s 0)) } := by
  have h1 := framedCubicChart_factor_app_coordinate p M s W η hη 2 hj F hF hz ψ hψ 1
  have h0 := framedCubicChart_factor_app_coordinate p M s W η hη 2 hj F hF hz ψ hψ 0
  unfold homogeneousCubicIdentityChartIdeal
  rw [Ideal.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton]
  change Ideal.span {((openRestrictionCoefficientIso W).hom
      (ψ.appTop ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF 2))).inv
        (homogeneousCubicChartCoordinate F hF 2 1)))),
      ((openRestrictionCoefficientIso W).hom
      (ψ.appTop ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF 2))).inv
        (homogeneousCubicChartCoordinate F hF 2 0))))} = _
  rw [h1,h0]

end VasiuICM
#print axioms VasiuICM.framedCubicChart_factor_map_identityIdeal
