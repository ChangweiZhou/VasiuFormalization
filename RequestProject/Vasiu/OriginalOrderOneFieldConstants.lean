import RequestProject.Vasiu.OriginalPositiveDivisorFieldDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual constant section, not an independently chosen generator,
spans the original order-one divisor sections over every field. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K]
    (A : AbelianSchemeCore (Spec (.of K))) [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_orderOne_field_constants_bijective :
    Function.Bijective (A.identityDivisorBaseConstants 1 ⊤) := by
  letI := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  obtain ⟨b⟩ := A.identityPrincipalParts_field_global_basis 1
  letI := Module.Finite.of_basis b
  letI := A.identityDivisor_finite_sections_of_principalParts 1
    ⟨⊤, isAffineOpen_top (Spec (.of K))⟩
  have hd : finrank Γ(Spec (.of K),⊤) Γ(Spec (.of K),⊤) =
      finrank Γ(Spec (.of K),⊤)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule 1),⊤) := by
    rw [Module.finrank_self]
    exact (A.identityDivisor_field_positive_finrank 0).symm
  have hi := A.identityDivisorBaseConstants_injective 1 ⊤
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderOne_field_constants_bijective
