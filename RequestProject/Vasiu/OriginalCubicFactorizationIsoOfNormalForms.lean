import RequestProject.Vasiu.OriginalCubicFactorizationClosedImmersion
import RequestProject.Vasiu.OriginalComplementChartMapInjective
import RequestProject.Vasiu.FilteredCubicIsIsoOfChartZero

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME actual original cubic factor is an isomorphism once its
polynomial pole normal forms are independent. All charts and geometric
properties are produced from original normalized Cartier/filtration data. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_orderThree_cubic_factorization_isIso_of_normalForms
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
    (hover : φ ≫ threeProjectiveSpaceOverAffine S = A.hom)
    (hind : ∀ p q : Polynomial Γ(S,⊤),
      p.eval₂ (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
          (A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x) +
        q.eval₂ (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
          (A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x) *
          A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y = 0 →
        p = 0 ∧ q = 0) :
    IsIso g := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  letI : IsClosedImmersion g :=
    A.identityDivisor_orderThree_cubic_factorization_isClosedImmersion
      U hpre t ht hI ξ hξ he hconst hfil x y hx hy
      a1 a2 a3 a4 a6 hrel φ hφ g hg hover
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
  have hinj := A.identityComplement_cubicChartOriginalSectionMap_injective_of_normalForms
    U.1 x y a1 a2 a3 a4 a6 hrel φ hφ g hg hover γ0 hγ0 hind
  letI : IsIso γ0 := cubicChart_isIso_of_originalSectionMap_injective
    A.identityComplement F hF 0 γ0 hinj
  obtain ⟨U2,hU2eq,hU2,γ2,hγ2,H2,_⟩ :=
    A.exists_identityDivisor_cubicChartTwo_source U.1 x y φ hφ F hF g hg
  exact filteredCubic_isIso_of_chartZero a1 a2 a3 a4 a6 g
    A.identityComplement U2 γ0 γ2 H0 H2

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderThree_cubic_factorization_isIso_of_normalForms
