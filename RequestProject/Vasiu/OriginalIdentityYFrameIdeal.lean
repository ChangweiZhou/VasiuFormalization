import RequestProject.Vasiu.OriginalIdentityYFrameCoordinates

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

/-- On a PRODUCED affine neighborhood of the WHOLE original identity, the
actual normalized projective coordinates u=X1/X2,v=X0/X2 generate EXACTLY
its original ideal. The y-frame and numerator units are produced from the
same leading-one x,y; none is an extra geometric assumption. -/
theorem exists_identityDivisor_yFrame_identity_ideal
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ2 : Γ((A.one.ker ^ (2 : ℕ)).toModules,U.1))
    (ξ3 : Γ((A.one.ker ^ (3 : ℕ)).toModules,U.1)) (hξ3 : IsFrameOn ξ3 U.1)
    (he2 : Hom.app (A.one.ker ^ (2 : ℕ)).toModulesι U.1 ξ2 = t^2)
    (he3 : Hom.app (A.one.ker ^ (3 : ℕ)).toModulesι U.1 ξ3 = t^3)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξ2 x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξ3 y = 1) :
    ∃ (W : A.carrier.affineOpens) (hWU : W.1 ≤ U.1),
      A.one ⁻¹ᵁ W.1 = ⊤ ∧
      ∃ hη : IsFrameOn ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op
        (y : Γ(A.identityDivisorModule 3,⊤))) W.1,
      A.one.ker.ideal W = Ideal.span
        { (frameSelfEquiv _ hη).symm ((A.identityDivisorModule 3).presheaf.map
            (homOfLE le_top).op (A.identityDivisorOrderThreeSections x y 1)),
          (frameSelfEquiv _ hη).symm ((A.identityDivisorModule 3).presheaf.map
            (homOfLE le_top).op (A.identityDivisorOrderThreeSections x y 0)) } := by
  let M := A.identityDivisorModule 3
  let c2 := A.identityDivisorFrameCoefficient 2 U.1 ξ2
    ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x)
  let c3 := A.identityDivisorFrameCoefficient 3 U.1 ξ3
    (M.presheaf.map (homOfLE le_top).op y)
  let W : A.carrier.affineOpens := A.carrier.affineBasicOpen (U := U) (c2*c3)
  have hWU : W.1 ≤ U.1 := A.carrier.basicOpen_le (c2*c3)
  have hdata := A.identityChart_common_leadingOne_basicOpen U hpre t c2 c3 hI hx hy
  dsimp only at hdata
  obtain ⟨hWpre,hc2,hc3,hIW⟩ := hdata
  let ζ := dualFrame ξ3 hξ3
  have hζ : IsFrameOn ζ U.1 := isFrameOn_dualFrame ξ3 hξ3
  let ζW := M.presheaf.map (homOfLE hWU).op ζ
  have hζW : IsFrameOn ζW W.1 := (hζ.map (homOfLE hWU)).mono hWU
  have hyU : M.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op
      (y : Γ(M,⊤)) = c3 • ζ := by
    have hc : (frameSelfEquiv ζ hζ).symm
        (M.presheaf.map (homOfLE le_top).op (y : Γ(M,⊤))) = c3 :=
      (A.identityDivisorFrameCoefficient_eq_dualFrameCoordinate 3 U.1 ξ3 hξ3 _).symm
    have hh := (frameSelfEquiv ζ hζ).apply_symm_apply
      (M.presheaf.map (homOfLE le_top).op (y : Γ(M,⊤)))
    rw [hc] at hh
    exact hh.symm
  have hyW : M.presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op
      (y : Γ(M,⊤)) =
      A.carrier.presheaf.map (homOfLE hWU).op c3 • ζW := by
    rw [← ModuleLocalGlue.res_comp M hWU le_top,hyU,M.map_smul]
  have hη : IsFrameOn (M.presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op
      (y : Γ(M,⊤))) W.1 := by
    rw [hyW]
    exact isFrameOn_smul_of_isUnit hζW hc3
  have hcoord := A.identityDivisor_orderThree_yFrame_coordinate_equations
    U t ξ2 ξ3 hξ3 he2 he3 x y W.1 hWU hη
  dsimp only at hcoord
  refine ⟨W,hWU,hWpre,hη,?_⟩
  exact hIW.trans (span_identity_coordinates_of_unit_numerators
    (A.carrier.presheaf.map (homOfLE hWU).op t) _ _
    (A.carrier.presheaf.map (homOfLE hWU).op c2)
    (A.carrier.presheaf.map (homOfLE hWU).op c3) hc2 hc3 hcoord.1 hcoord.2).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_yFrame_identity_ideal
