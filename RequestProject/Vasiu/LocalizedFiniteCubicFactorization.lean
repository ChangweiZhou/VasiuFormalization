import RequestProject.Vasiu.OriginalRelativeCubicFactorizationFinite
import RequestProject.Vasiu.LocalizedMatchedFilteredProjectiveData

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Actual finite factorization data, retaining SAME x,y, prescribed bases,
filtered coefficients, supported projective map and structural readbacks.
This is not an isomorphism or a closed-immersion assertion. -/
def HasFiniteFilteredCubicFactorization {S : Scheme.{u}} [IsAffine S]
    (A : AbelianSchemeCore S) : Prop :=
  ∃ hsm : SmoothOfRelativeDimension 1 A.hom,
    letI : SmoothOfRelativeDimension 1 A.hom := hsm
    ∃ (O : A.carrier.affineOpens)
      (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
      (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
      (a1 a2 a3 a4 a6 : Γ(S,⊤))
      (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
      (g : A.carrier ⟶ HomogeneousCubicScheme
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)),
      HasPrescribedLowPoleBases A x y ∧
      A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6 ∧
      HasOrderThreeSupportedGlobalProjReadback A O.1 x y φ ∧
      φ ≫ threeProjectiveSpaceOverAffine S = A.hom ∧
      g ≫ homogeneousCubicSchemeι
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) = φ ∧
      g ≫ (homogeneousCubicSchemeι
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
          threeProjectiveSpaceOverAffine S) = A.hom ∧ IsFinite g

/-- Retain the existing matched choices and add the PROVED finite original
map. No independently produced neighborhoods or projective maps are joined. -/
theorem hasFiniteFilteredCubicFactorization_of_matched
    {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
    (h : HasMatchedFilteredProjectiveData A) : HasFiniteFilteredCubicFactorization A := by
  obtain ⟨hsm,O,hpre,t,ht,hI,ξ,hξ,he,x,y,hbases,hx,hy,
    a1,a2,a3,a4,a6,hrel,φ,hφ,hover⟩ := h
  letI : SmoothOfRelativeDimension 1 A.hom := hsm
  have hlocal := A.identityDivisor_two_cubic_chart_factorizations
    O t ht ξ hξ he x y a1 a2 a3 a4 a6 hrel φ hφ
  obtain ⟨g,hg,hunique⟩ :=
    A.existsUnique_identityDivisor_global_cubic_factorization φ a1 a2 a3 a4 a6 hlocal
  have hfinite : IsFinite g := A.identityDivisor_orderThree_cubic_factorization_isFinite
    O t hI (ξ 3) (hξ 3) (he 3) x y φ hφ
    (filteredWeierstrassCubic a1 a2 a3 a4 a6)
    (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) g hg hover
  exact ⟨hsm,O,x,y,a1,a2,a3,a4,a6,φ,g,hbases,hrel,hφ,hover,hg,
    A.identityDivisor_global_cubic_factorization_over_base φ a1 a2 a3 a4 a6 g hg hover,hfinite⟩

/-- Every original point has ONE produced noetherian-base neighborhood with
actual finite cubic factorization and all matched x,y/coefficient readbacks. -/
theorem exists_localized_finite_filtered_cubic_factorization
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      HasFiniteFilteredCubicFactorization (A.baseChange V.1.ι) := by
  obtain ⟨V,hs,hdata⟩ := A.exists_localized_matched_filtered_projective_data s
  letI : IsAffine V.1.toScheme := V.2
  exact ⟨V,hs,hasFiniteFilteredCubicFactorization_of_matched (A.baseChange V.1.ι) hdata⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.hasFiniteFilteredCubicFactorization_of_matched
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_finite_filtered_cubic_factorization
