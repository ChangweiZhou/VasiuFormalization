import RequestProject.Vasiu.OriginalIdentityCoordinateNeighborhood
import RequestProject.Vasiu.FramedProjectiveCoordinateRestriction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Actual coordinates in the normalized y-frame, stated without division:
c3*u=t*c2 and c3*v=t³. These are the literal coordinates underlying the
native projective constructor after its checked coefficient-ring iso. -/
theorem identityDivisor_orderThree_yFrame_coordinate_equations
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ξ2 : Γ((A.one.ker ^ (2 : ℕ)).toModules,U.1))
    (ξ3 : Γ((A.one.ker ^ (3 : ℕ)).toModules,U.1)) (hξ3 : IsFrameOn ξ3 U.1)
    (he2 : Hom.app (A.one.ker ^ (2 : ℕ)).toModulesι U.1 ξ2 = t^2)
    (he3 : Hom.app (A.one.ker ^ (3 : ℕ)).toModulesι U.1 ξ3 = t^3)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (W : A.carrier.Opens) (hWU : W ≤ U.1)
    (hη : IsFrameOn ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op
      (y : Γ(A.identityDivisorModule 3,⊤))) W) :
    let M := A.identityDivisorModule 3
    let s := A.identityDivisorOrderThreeSections x y
    let η := M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op (y : Γ(M,⊤))
    let c2 := A.identityDivisorFrameCoefficient 2 U.1 ξ2
      ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x)
    let c3 := A.identityDivisorFrameCoefficient 3 U.1 ξ3
      (M.presheaf.map (homOfLE le_top).op y)
    let r := (A.carrier.presheaf.map (homOfLE hWU).op).hom
    r c3 * (frameSelfEquiv η hη).symm (M.presheaf.map (homOfLE le_top).op (s 1)) = r t * r c2 ∧
    r c3 * (frameSelfEquiv η hη).symm (M.presheaf.map (homOfLE le_top).op (s 0)) = (r t)^3 := by
  dsimp only
  let M := A.identityDivisorModule 3
  let s := A.identityDivisorOrderThreeSections x y
  let ζ := dualFrame ξ3 hξ3
  have hζ : IsFrameOn ζ U.1 := isFrameOn_dualFrame ξ3 hξ3
  let ζW := M.presheaf.map (homOfLE hWU).op ζ
  have hζW : IsFrameOn ζW W := (hζ.map (homOfLE hWU)).mono hWU
  let η := M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op (y : Γ(M,⊤))
  let c2 := A.identityDivisorFrameCoefficient 2 U.1 ξ2
    ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x)
  let c3 := A.identityDivisorFrameCoefficient 3 U.1 ξ3
    (M.presheaf.map (homOfLE le_top).op y)
  let r := (A.carrier.presheaf.map (homOfLE hWU).op).hom
  have hc := A.identityDivisor_orderThree_dualFrame_coordinates U t ξ2 ξ3 hξ3 he2 he3 x y
  dsimp only at hc
  have hi := (ConcreteCategory.bijective_of_isIso (openRestrictionCoefficientIso U.1).inv).1
  have hc0 : (frameSelfEquiv ζ hζ).symm (M.presheaf.map (homOfLE le_top).op (s 0)) = t^3 :=
    hi hc.1
  have hc1 : (frameSelfEquiv ζ hζ).symm (M.presheaf.map (homOfLE le_top).op (s 1)) = t*c2 :=
    hi hc.2.1
  have hc2 : (frameSelfEquiv ζ hζ).symm (M.presheaf.map (homOfLE le_top).op (y : Γ(M,⊤))) = c3 :=
    (A.identityDivisorFrameCoefficient_eq_dualFrameCoordinate 3 U.1 ξ3 hξ3 _).symm
  have hw0 : (frameSelfEquiv ζW hζW).symm
      (M.presheaf.map (homOfLE le_top).op (s 0)) = (r t)^3 := by
    rw [← frameCoefficient_global_restrict M hWU ζ hζ (s 0)]
    exact (congrArg r hc0).trans (map_pow r t 3)
  have hw1 : (frameSelfEquiv ζW hζW).symm
      (M.presheaf.map (homOfLE le_top).op (s 1)) = r t*r c2 := by
    rw [← frameCoefficient_global_restrict M hWU ζ hζ (s 1)]
    exact (congrArg r hc1).trans (map_mul r t c2)
  have hw2 : (frameSelfEquiv ζW hζW).symm η = r c3 := by
    rw [← frameCoefficient_global_restrict M hWU ζ hζ (y : Γ(M,⊤))]
    exact congrArg r hc2
  constructor
  · have hh := frame_coordinates_transition ζW η hζW hη
      (M.presheaf.map (homOfLE le_top).op (s 1))
    rw [hw1,hw2] at hh
    exact hh.symm
  · have hh := frame_coordinates_transition ζW η hζW hη
      (M.presheaf.map (homOfLE le_top).op (s 0))
    rw [hw0,hw2] at hh
    exact hh.symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderThree_yFrame_coordinate_equations
