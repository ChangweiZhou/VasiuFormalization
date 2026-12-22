import RequestProject.Vasiu.SuppliedChartObstructionRangeOne
import RequestProject.Vasiu.IdentityDivisorFieldDimensionBounds

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual positive identity-divisor dimensions over the original field base.
The obstruction is the original base-linear derived map, not a substituted
rank-one map. Its image dimension is derived from the checked weighted
Mittag–Leffler criterion. No relative base-change or flatness claim is made. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalParts_field_positive_image_finrank (n : ℕ) :
    finrank Γ(Spec (.of K),⊤)
      (A.identityPrincipalPartsBaseDerivedLinear (n+1) ⊤).range = 1 := by
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨V,U,hs,hUV,hpre,τ,hτ,hIdeal⟩ := A.exists_identity_cartier_affineChart s
  obtain ⟨ω,hω⟩ := A.exists_global_differential_frame
  exact A.identityPrincipalParts_suppliedChart_range_finrank_one
    s U V hUV hpre hs τ hτ hIdeal ω hω n

theorem identityDivisor_field_positive_finrank (n : ℕ) :
    finrank Γ(Spec (.of K),⊤)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) = n+1 := by
  exact (A.identityDivisor_field_finrank_eq_iff_obstruction_image (n+1)).mpr
    (A.identityPrincipalParts_field_positive_image_finrank n)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_field_positive_image_finrank
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_field_positive_finrank
