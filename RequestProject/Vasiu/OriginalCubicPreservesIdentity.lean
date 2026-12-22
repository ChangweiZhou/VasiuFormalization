import RequestProject.Vasiu.OriginalCubicIdentityAugmentation
import RequestProject.Vasiu.SameCubicGlobalIdentityIdeal
import RequestProject.Vasiu.OriginalCubicChartTwoSource
import RequestProject.Vasiu.OriginalRelativeCubicFactorizationFinite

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
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual original factor carries the original identity SECTION to
canonical infinity. Both the whole-identity chart and its pulled ideal
are produced from the SAME shared normalized geometric data. -/
theorem identityDivisor_cubic_factorization_preserves_identity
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
    (hover : φ ≫ threeProjectiveSpaceOverAffine S = A.hom) :
    A.one ≫ g = filteredCubicInfinity S a1 a2 a3 a4 a6 := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  letI : IsFinite g := A.identityDivisor_orderThree_cubic_factorization_isFinite
    U t hI (ξ 3) (hξ 3) (he 3) x y φ hφ F hF g hg hover
  obtain ⟨U2,_,hU2,γ,hγ,_,_⟩ :=
    A.exists_identityDivisor_cubicChartTwo_source U.1 x y φ hφ F hF g hg
  have hmap := A.sameCubicChartTwo_global_identity_ideal
    U hpre t ht hI ξ hξ he x y hx hy a1 a2 a3 a4 a6 hrel φ hφ g hg U2 hU2 γ hγ
  have hbase : g ≫ (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S) =
      A.hom := by rw [← Category.assoc,hg,hover]
  exact A.one_comp_cubic_eq_infinity_of_pulled_identity_ideal
    a1 a2 a3 a4 a6 g hbase U2 hU2 γ hγ hmap

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_cubic_factorization_preserves_identity
