import RequestProject.Vasiu.IdentityDivisorFieldFinrankDefect

/-! # Actual field-level dimension bounds and the precise remaining rank criterion -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- Original positive-divisor sections contain constants and have dimension at most n+1. -/
theorem identityDivisor_field_finrank_bounds (n : ℕ) :
    1 ≤ finrank Γ(Spec (CommRingCat.of K), ⊤)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), ⊤) ∧
      finrank Γ(Spec (CommRingCat.of K), ⊤)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), ⊤) ≤ n + 1 := by
  letI := (isField_of_isIntegral_of_subsingleton (Spec (CommRingCat.of K))).toField
  obtain ⟨b⟩ := A.identityPrincipalParts_field_global_basis n
  letI := Module.Finite.of_basis b
  letI := A.identityDivisor_finite_sections_of_principalParts n
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of K))⟩
  have hc := LinearMap.finrank_le_finrank_of_injective
    (A.identityDivisorBaseConstants_injective n ⊤)
  simp only [Module.finrank_self] at hc
  have hd := A.identityDivisor_field_finrank_defect n
  exact ⟨hc, by omega⟩

/-- The expected positive-section rank is exactly the missing image-dimension-one assertion. -/
theorem identityDivisor_field_finrank_eq_iff_obstruction_image (n : ℕ) :
    finrank Γ(Spec (CommRingCat.of K), ⊤)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), ⊤) = n ↔
      finrank Γ(Spec (CommRingCat.of K), ⊤)
        (A.identityPrincipalPartsBaseDerivedLinear n ⊤).range = 1 := by
  have h := A.identityDivisor_field_finrank_defect n
  omega

/-- The genuine connecting image has dimension at most n, regardless of the full H1. -/
theorem identityPrincipalParts_field_image_finrank_le (n : ℕ) :
    finrank Γ(Spec (CommRingCat.of K), ⊤)
      (A.identityPrincipalPartsBaseDerivedLinear n ⊤).range ≤ n := by
  have h := A.identityDivisor_field_finrank_defect n
  have hl := (A.identityDivisor_field_finrank_bounds n).1
  omega

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_field_finrank_bounds
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_field_finrank_eq_iff_obstruction_image
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_field_image_finrank_le
