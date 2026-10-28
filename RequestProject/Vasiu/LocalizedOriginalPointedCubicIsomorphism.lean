import RequestProject.Vasiu.OriginalCubicPreservesIdentity
import RequestProject.Vasiu.OriginalCubicFactorizationIso
import RequestProject.Vasiu.OriginalGlobalCubicFactorization
import RequestProject.Vasiu.LocalizedNormalizedLowPoleBases

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- ONE original affine base neighborhood, SAME normalized low-pole sections,
SAME filtered coefficients and projective map, and an actual isomorphism
onto the genuine global cubic, carrying the ORIGINAL identity SECTION to
canonical infinity, with projective closed immersion retained. No discarded
chart data is reconstructed from an older existential packet. -/
theorem exists_localized_original_pointed_cubic_isomorphism (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      let B := A.baseChange V.1.ι
      ∃ hsm : SmoothOfRelativeDimension 1 B.hom,
        letI : SmoothOfRelativeDimension 1 B.hom := hsm
        ∃ (O : B.carrier.affineOpens)
          (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
        (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤))
        (a1 a2 a3 a4 a6 : Γ(V.1.toScheme,⊤))
        (φ : B.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(V.1.toScheme,⊤)))
        (g : B.carrier ⟶ HomogeneousCubicScheme
          (filteredWeierstrassCubic a1 a2 a3 a4 a6)
          (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)),
        HasPrescribedLowPoleBases B x y ∧
        B.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6 ∧
        HasOrderThreeSupportedGlobalProjReadback B O.1 x y φ ∧
        HasOrderThreeGlobalProjReadback B x y φ ∧
        φ ≫ threeProjectiveSpaceOverAffine V.1.toScheme = B.hom ∧
        g ≫ homogeneousCubicSchemeι _ _ = φ ∧
        g ≫ (homogeneousCubicSchemeι _ _ ≫ threeProjectiveSpaceOverAffine V.1.toScheme) = B.hom ∧
        B.one ≫ g = filteredCubicInfinity V.1.toScheme a1 a2 a3 a4 a6 ∧
        IsIso g ∧ IsClosedImmersion g ∧ IsClosedImmersion φ := by
  obtain ⟨V,hs,O,hpre,t,ht,hI,ξ,hξ,he,hconst,hfil,x,y,hx,hy,hbases⟩ :=
    A.exists_localized_normalized_lowPole_bases s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  obtain ⟨a6,a4,a3,a2,a1,hrel⟩ := B.exists_identityDivisor_filtered_weierstrass_relation
    hconst O hpre t ht hI ξ hξ he x y hx hy
  obtain ⟨φ,hφ,hover⟩ := B.exists_identityDivisor_orderThree_supported_globalProj
    O hpre (ξ 3) (hξ 3) x y hy
  have hlocal := B.identityDivisor_two_cubic_chart_factorizations
    O t ht ξ hξ he x y a1 a2 a3 a4 a6 hrel φ hφ
  obtain ⟨g,hg,huniq⟩ := B.existsUnique_identityDivisor_global_cubic_factorization
    φ a1 a2 a3 a4 a6 hlocal
  have hgover := B.identityDivisor_global_cubic_factorization_over_base
    φ a1 a2 a3 a4 a6 g hg hover
  letI : IsIso g :=
    B.identityDivisor_orderThree_cubic_factorization_isIso
      O hpre t ht hI ξ hξ he hconst hfil x y hx hy a1 a2 a3 a4 a6 hrel φ hφ g hg hover
  have hpoint := B.identityDivisor_cubic_factorization_preserves_identity
    O hpre t ht hI ξ hξ he x y hx hy a1 a2 a3 a4 a6 hrel φ hφ g hg hover
  have hφclosed : IsClosedImmersion φ := by
    rw [← hg]
    infer_instance
  exact ⟨V,hs,inferInstance,O,x,y,a1,a2,a3,a4,a6,φ,g,hbases,hrel,hφ,
    HasOrderThreeSupportedGlobalProjReadback.forget B hφ,hover,hg,hgover,hpoint,
    inferInstance,inferInstance,hφclosed⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_original_pointed_cubic_isomorphism
