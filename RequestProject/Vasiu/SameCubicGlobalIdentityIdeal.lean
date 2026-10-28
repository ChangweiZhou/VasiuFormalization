import RequestProject.Vasiu.CubicChartIdealRestriction
import RequestProject.Vasiu.SameCubicNearIdentityIdeal
import RequestProject.Vasiu.SameCubicOffIdentityIdeal
import RequestProject.Vasiu.OriginalGlobalProjIdentityComplement

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The literal target identity ideal pulls back on the ENTIRE actual chart2
source to the original identity ideal. Both local equalities are PRODUCED:
the shared-equation identity neighborhood and the invertible off-identity
coordinate. Native original-affine stalk locality then gives ring-ideal equality. -/
theorem sameCubicChartTwo_global_identity_ideal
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
    (homogeneousCubicIdentityChartIdeal
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)).map
      (cubicChartOriginalSectionMap U2.1 _ _ 2 γ) = A.one.ker.ideal U2 := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  obtain ⟨W,hWU2,hWpre,hWideal⟩ := A.exists_sameCubicChartTwo_near_identity_ideal
    U hpre t ht hI ξ hξ he x y hx hy a1 a2 a3 a4 a6 hrel φ hφ g hg U2 hU2 γ hγ
  have hzero : g ⁻¹ᵁ (homogeneousCubicSchemeι F hF ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
        (MvPolynomial.X (0 : Fin 3))) = A.identityComplement := by
    rw [← Scheme.Hom.comp_preimage,hg]
    exact A.identityDivisor_orderThree_globalProj_preimage_zero
      U t hI (ξ 3) (hξ 3) (he 3) x y φ hφ
  apply ideal_eq_original_of_local_restrictions A.one.ker U2
  intro p hp
  by_cases hpW : p ∈ W.1
  · refine ⟨W,hWU2,hpW,?_⟩
    rw [Ideal.map_map,cubicChartOriginalSectionMap_restrict]
    exact hWideal
  · have hpC : p ∈ A.identityComplement := by
      intro hpr
      obtain ⟨s,rfl⟩ := hpr
      apply hpW
      have hs : s ∈ A.one ⁻¹ᵁ W.1 := by rw [hWpre]; trivial
      exact hs
    obtain ⟨_,⟨V,hV,rfl⟩,hpV,hsub⟩ :=
      A.carrier.isBasis_affineOpens.exists_subset_of_mem_open
        (show p ∈ (U2.1 ⊓ A.identityComplement : A.carrier.Opens) from ⟨hp,hpC⟩)
        (U2.1 ⊓ A.identityComplement).isOpen
    let VA : A.carrier.affineOpens := ⟨V,hV⟩
    have hVU2 : VA.1 ≤ U2.1 := fun _ hz => (hsub hz).1
    have hVC : VA.1 ≤ A.identityComplement := fun _ hz => (hsub hz).2
    have hγV : (A.carrier.homOfLE hVU2 ≫ γ) ≫ homogeneousCubicChartToScheme F hF 2 =
        VA.1.ι ≫ g := by
      rw [Category.assoc,hγ]
      simp
    refine ⟨VA,hVU2,hpV,?_⟩
    rw [Ideal.map_map,cubicChartOriginalSectionMap_restrict]
    exact A.sameCubicChartTwo_off_identity_ideal F hF g hzero VA hVC
      (A.carrier.homOfLE hVU2 ≫ γ) hγV

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.sameCubicChartTwo_global_identity_ideal
