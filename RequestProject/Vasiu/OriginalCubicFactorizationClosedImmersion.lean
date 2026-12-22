import RequestProject.Vasiu.OriginalActualComplementChartClosedImmersion
import RequestProject.Vasiu.OriginalComplementChartCartesian
import RequestProject.Vasiu.OriginalCubicChartTwoSource
import RequestProject.Vasiu.CubicChartOverlapAwaySurjectivity
import RequestProject.Vasiu.SameCubicChartTwoNakayama
import RequestProject.Vasiu.CubicChartSectionSurjectiveClosedImmersion
import RequestProject.Vasiu.FilteredCubicClosedImmersionOfCharts

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Closed immersion of the SAME original-family filtered cubic factor.
All local chart maps, their finiteness, and chart-two surjectivity are produced
from the shared normalized filtration and the actual supported map. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_orderThree_cubic_factorization_isClosedImmersion
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (hfil : HasNativeLeadingFiltration A U hpre ξ)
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
    (hg : g ≫ homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) = φ)
    (hover : φ ≫ threeProjectiveSpaceOverAffine S = A.hom) :
    IsClosedImmersion g := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  letI : IsFinite g :=
    A.identityDivisor_orderThree_cubic_factorization_isFinite U t hI
      (ξ 3) (hξ 3) (he 3) x y φ hφ F hF g hg hover
  obtain ⟨γ0,⟨hclosed0,hγ0⟩,_⟩ :=
    A.existsUnique_identityComplement_cubic_chart_closedImmersion
      U hpre t ht hI ξ hξ he hconst hfil x y hx hy
      a1 a2 a3 a4 a6 hrel φ hφ g hg hover
  letI : IsClosedImmersion γ0 := hclosed0
  have hzero : g ⁻¹ᵁ (homogeneousCubicSchemeι F hF ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
        (MvPolynomial.X (0 : Fin 3))) = A.identityComplement := by
    rw [← Scheme.Hom.comp_preimage,hg]
    exact A.identityDivisor_orderThree_globalProj_preimage_zero U t hI
      (ξ 3) (hξ 3) (he 3) x y φ hφ
  have H0 := A.identityComplement_cubicChart_isPullback F hF g γ0 hγ0 hzero
  obtain ⟨U2,hU2eq,hU2,γ2,hγ2,H2,_⟩ :=
    A.exists_identityDivisor_cubicChartTwo_source U.1 x y φ hφ F hF g hg
  letI : IsAffine U2.1.toScheme := U2.2
  letI : IsFinite γ2 :=
    MorphismProperty.of_isPullback (P := @IsFinite) H2.flip inferInstance
  have hv := cubicChartOriginalSectionMap_away_zero_surjective F hF g
    A.identityComplement U2 γ0 γ2 H0 H2
  have hbase : g ≫ (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S) =
      A.hom := by
    rw [← Category.assoc,hg,hover]
  have hs := A.sameCubicChartTwo_sectionMap_surjective_of_away
    U hpre t ht hI ξ hξ he x y hx hy a1 a2 a3 a4 a6 hrel φ hφ g hg
    U2 hU2 γ2 hγ2 hbase hv
  letI : IsClosedImmersion γ2 :=
    cubicChart_isClosedImmersion_of_originalSectionMap_surjective U2.1 F hF 2 γ2 hs
  exact filteredCubic_isClosedImmersion_of_cartesian_charts a1 a2 a3 a4 a6 g
    A.identityComplement.ι U2.1.ι γ0 γ2 H0 H2

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderThree_cubic_factorization_isClosedImmersion
