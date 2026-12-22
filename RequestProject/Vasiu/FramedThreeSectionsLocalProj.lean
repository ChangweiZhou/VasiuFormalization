import RequestProject.Vasiu.ThreeCoordinatesLocalProj
import RequestProject.Vasiu.OriginalPrincipalPartsOpenSections

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Coordinates of actual global line-module sections in an actual frame,
transported by the native open-restriction coefficient-ring isomorphism. -/
def framedThreeSectionCoordinates
    {X : Scheme.{u}} (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (U : X.Opens) (η : Γ(M,U)) (hη : IsFrameOn η U) :
    Fin 3 → Γ(U.toScheme,⊤) := fun i =>
  (openRestrictionCoefficientIso U).inv.hom
    ((frameSelfEquiv η hη).symm (M.presheaf.map (homOfLE le_top).op (s i)))

/-- A section used as the actual chart frame has coordinate one in the
actual open-scheme global ring, not only in an identified carrier ring. -/
theorem framedThreeSectionCoordinates_normalized
    {X : Scheme.{u}} (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (U : X.Opens) (η : Γ(M,U)) (hη : IsFrameOn η U)
    (j : Fin 3) (hj : M.presheaf.map (homOfLE le_top).op (s j) = η) :
    framedThreeSectionCoordinates M s U η hη j = 1 := by
  have he : frameSelfEquiv η hη (1 : Γ(X,U)) = η := by
    change (1 : Γ(X,U)) • η = η
    exact one_smul _ _
  unfold framedThreeSectionCoordinates
  have hc : (frameSelfEquiv η hη).symm η = 1 := by
    simpa only [LinearEquiv.symm_apply_apply] using!
      (congrArg (frameSelfEquiv η hη).symm he).symm
  rw [hj,hc]
  exact map_one _

/-- The local projective map constructed from the genuine three sections.
Its polynomial coefficient map is literally (U.ι ≫ p).appTop. No global
gluing, relative target identification, or projective embedding is asserted. -/
def framedThreeSectionsLocalProj
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (U : X.Opens) (η : Γ(M,U)) (hη : IsFrameOn η U)
    (j : Fin 3) (hj : M.presheaf.map (homOfLE le_top).op (s j) = η) :
    U.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) :=
  relativeThreeCoordinatesToProj (U.ι ≫ p)
    (framedThreeSectionCoordinates M s U η hη) j
    (framedThreeSectionCoordinates_normalized M s U η hη j hj)

/-- Literal coordinate-open readback for the constructed local map. -/
theorem framedThreeSectionsLocalProj_preimage_basicOpen
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (U : X.Opens) (η : Γ(M,U)) (hη : IsFrameOn η U)
    (j : Fin 3) (hj : M.presheaf.map (homOfLE le_top).op (s j) = η) (i : Fin 3) :
    framedThreeSectionsLocalProj p M s U η hη j hj ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X i) =
      U.toScheme.basicOpen (framedThreeSectionCoordinates M s U η hη i) := by
  exact threeCoordinatesToProj_preimage_basicOpen U.toScheme (U.ι ≫ p).appTop.hom
    (framedThreeSectionCoordinates M s U η hη) j
    (framedThreeSectionCoordinates_normalized M s U η hη j hj) i

end VasiuICM
#print axioms VasiuICM.framedThreeSectionsLocalProj
#print axioms VasiuICM.framedThreeSectionsLocalProj_preimage_basicOpen
