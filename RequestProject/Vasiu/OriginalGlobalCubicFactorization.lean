import RequestProject.Vasiu.OriginalTwoCubicChartFactorizations
import RequestProject.Vasiu.GlobalHomogeneousCubicScheme
import RequestProject.Vasiu.ClosedImmersionFactorizationGluing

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

/-- The original actual projective morphism factors uniquely through the
GENUINE global cubic closed subscheme. The source is not asserted to be
isomorphic to the cubic, nor is its map asserted to be an immersion. -/
theorem existsUnique_identityDivisor_global_cubic_factorization
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hlocal : HasOrderThreeCubicChartFactorizations A φ a1 a2 a3 a4 a6) :
    let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
    let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
    ∃! g : A.carrier ⟶ HomogeneousCubicScheme F hF,
      g ≫ homogeneousCubicSchemeι F hF = φ := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  obtain ⟨D,C,hpre,hcover,hoff,ψD,ψC,hψD,hψC⟩ := hlocal
  have hD : (ψD ≫ homogeneousCubicChartToScheme F hF 2) ≫
      homogeneousCubicSchemeι F hF = D.1.ι ≫ φ := by
    rw [Category.assoc,homogeneousCubicChartToScheme_fac]
    exact hψD
  have hC : (ψC ≫ homogeneousCubicChartToScheme F hF 0) ≫
      homogeneousCubicSchemeι F hF = C.ι ≫ φ := by
    rw [Category.assoc,homogeneousCubicChartToScheme_fac]
    exact hψC
  exact existsUnique_closedImmersion_factorization φ (homogeneousCubicSchemeι F hF)
    D.1 C hcover (ψD ≫ homogeneousCubicChartToScheme F hF 2)
      (ψC ≫ homogeneousCubicChartToScheme F hF 0) hD hC

/-- Any such literal factorization is over the actual affine base whenever
the original projective morphism is; this is just associativity/readback. -/
theorem identityDivisor_global_cubic_factorization_over_base
    [IsAffine S]
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (g : A.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    (hg : g ≫ homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) = φ)
    (hφ : φ ≫ threeProjectiveSpaceOverAffine S = A.hom) :
    g ≫ (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S) = A.hom := by
  rw [← Category.assoc,hg,hφ]

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- ONE produced original neighborhood/family, SAME x,y/bases and SAME
coefficients/projective map, now with a genuine global cubic factorization
over that base. No model isomorphism or embedding is claimed. -/
theorem exists_localized_orderThree_global_cubic_factorization (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      let B := A.baseChange V.1.ι
      ∃ (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
        (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤))
        (a1 a2 a3 a4 a6 : Γ(V.1.toScheme,⊤))
        (φ : B.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(V.1.toScheme,⊤)))
        (g : B.carrier ⟶ HomogeneousCubicScheme
          (filteredWeierstrassCubic a1 a2 a3 a4 a6)
          (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)),
        HasPrescribedLowPoleBases B x y ∧ HasOrderThreeGlobalProjReadback B x y φ ∧
        φ ≫ threeProjectiveSpaceOverAffine V.1.toScheme = B.hom ∧
        g ≫ homogeneousCubicSchemeι
          (filteredWeierstrassCubic a1 a2 a3 a4 a6)
          (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) = φ ∧
        g ≫ (homogeneousCubicSchemeι
          (filteredWeierstrassCubic a1 a2 a3 a4 a6)
          (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
            threeProjectiveSpaceOverAffine V.1.toScheme) = B.hom := by
  obtain ⟨V,hs,x,y,a1,a2,a3,a4,a6,φ,hbases,hread,hover,hlocal⟩ :=
    A.exists_localized_orderThree_two_cubic_chart_factorizations s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  obtain ⟨g,hg,hunique⟩ :=
    B.existsUnique_identityDivisor_global_cubic_factorization φ a1 a2 a3 a4 a6 hlocal
  exact ⟨V,hs,x,y,a1,a2,a3,a4,a6,φ,g,hbases,hread,hover,hg,
    B.identityDivisor_global_cubic_factorization_over_base φ a1 a2 a3 a4 a6 g hg hover⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderThree_global_cubic_factorization
