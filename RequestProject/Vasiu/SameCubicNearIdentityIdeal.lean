import RequestProject.Vasiu.SameCubicChartRestrictionReadback
import RequestProject.Vasiu.FramedSectionIdealRestriction
import RequestProject.Vasiu.CubicChartCoordinateIdealPullback
import RequestProject.Vasiu.OriginalIdentityYFrameIdeal
import RequestProject.Vasiu.OriginalFixedRelationCubicVanishing
import RequestProject.Vasiu.FramedPolynomialRestriction
import RequestProject.Vasiu.FramedHomogeneousVanishing
import RequestProject.Vasiu.OriginalDivisorFiniteFlatCechCover
import RequestProject.Vasiu.OriginalSupportedGlobalProj

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The SAME global chart2 map, restricted to a produced affine identity
neighborhood, pulls the literal target ideal back to the ORIGINAL identity
ideal. Neither a new chart factor nor a supplied ideal equality is used. -/
theorem exists_sameCubicChartTwo_near_identity_ideal
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1)
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6)
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U.1 x y φ)
    (g : A.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    (hg : g ≫ homogeneousCubicSchemeι _ _ = φ)
    (U2 : A.carrier.affineOpens) (hU2 : A.one ⁻¹ᵁ U2.1 = ⊤)
    (γ : U2.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2)))
    (hγ : γ ≫ homogeneousCubicChartToScheme _ _ 2 = U2.1.ι ≫ g) :
    ∃ (W : A.carrier.affineOpens) (hWU2 : W.1 ≤ U2.1),
      A.one ⁻¹ᵁ W.1 = ⊤ ∧
      (homogeneousCubicIdentityChartIdeal
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)).map
        (cubicChartOriginalSectionMap W.1 _ _ 2 (A.carrier.homOfLE hWU2 ≫ γ)) =
      A.one.ker.ideal W := by
  let M := A.identityDivisorModule 3
  let s := A.identityDivisorOrderThreeSections x y
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  obtain ⟨W0,hW0U,hW0pre,hη0,hIW0⟩ := A.exists_identityDivisor_yFrame_identity_ideal
    U hpre t hI (ξ 2) (ξ 3) (hξ 3) (he 2) (he 3) x y hx hy
  obtain ⟨D,C,hDU,hDpre,hcover,hoff,hD,hC,h0,hφD,hφC⟩ := hφ
  let WD : A.carrier.affineOpens := ⟨W0.1 ⊓ D.1,A.identityDivisor_affine_intersection W0 D⟩
  let W : A.carrier.affineOpens := ⟨WD.1 ⊓ U2.1,A.identityDivisor_affine_intersection WD U2⟩
  have hWW0 : W.1 ≤ W0.1 := inf_le_left.trans inf_le_left
  have hWD : W.1 ≤ D.1 := inf_le_left.trans inf_le_right
  have hWU2 : W.1 ≤ U2.1 := inf_le_right
  have hWU : W.1 ≤ U.1 := hWW0.trans hW0U
  have hWpre : A.one ⁻¹ᵁ W.1 = ⊤ := by
    change A.one ⁻¹ᵁ ((W0.1 ⊓ D.1) ⊓ U2.1) = ⊤
    simp only [Scheme.Hom.preimage_inf,hW0pre,hDpre,hU2,inf_top_eq]
  let η0 := M.presheaf.map (homOfLE (show W0.1 ≤ ⊤ from le_top)).op (y : Γ(M,⊤))
  let η := M.presheaf.map (homOfLE hWW0).op η0
  have hη : IsFrameOn η W.1 := (hη0.map (homOfLE hWW0)).mono hWW0
  have hj0 : M.presheaf.map (homOfLE (show W0.1 ≤ ⊤ from le_top)).op (s 2) = η0 := by
    simp only [s,identityDivisorOrderThreeSections,if_neg (by decide : (2 : Fin 3) ≠ 0),
      if_neg (by decide : (2 : Fin 3) ≠ 1)]
    rfl
  have hj : M.presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op (s 2) = η :=
    normalized_section_restrict_frame M s hWW0 η0 2 hj0
  have hIW := framedGlobalSectionIdeal_restrict A.one.ker M s W0 W hWW0 η0 hη0 hIW0
  have hzU := A.identityDivisor_dualFrame_cubic_vanishing_of_filtered_relation
    U t ht ξ hξ he x y a1 a2 a3 a4 a6 hrel
  have hzW : MvPolynomial.eval₂Hom (W.1.ι ≫ A.hom).appTop.hom
      (framedThreeSectionCoordinates M s W.1 η hη) F = 0 := by
    apply framedThreeSectionCoordinates_homogeneous_vanishing A.hom M s W.1 η
      (M.presheaf.map (homOfLE hWU).op (dualFrame (ξ 3) (hξ 3))) hη
      (((isFrameOn_dualFrame (ξ 3) (hξ 3)).map (homOfLE hWU)).mono hWU) F 3 hF
    rw [← framedThreeSectionCoordinates_polynomial_restrict A.hom M s hWU
      (dualFrame (ξ 3) (hξ 3)) (isFrameOn_dualFrame (ξ 3) (hξ 3)) F,hzU,map_zero]
  have hψ := sameCubicChart_restriction_framed_readback A.hom M s F hF φ g hg
    2 U2.1 D.1 W.1 hWU2 hWD γ hγ _ hD rfl hφD η hη hj
  refine ⟨W,hWU2,hWpre,?_⟩
  exact (framedCubicChart_factor_map_identityIdeal A.hom M s W.1 η hη hj F hF hzW
    (A.carrier.homOfLE hWU2 ≫ γ) hψ).trans hIW.symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_sameCubicChartTwo_near_identity_ideal
