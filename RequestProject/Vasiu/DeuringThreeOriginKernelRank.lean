import RequestProject.Vasiu.DeuringThreeOriginKernelProduct
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The actual H-local kernel quotient has dimension two, with its literal
coefficient map and original two labeled evaluations. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance originKernelExplicitModule : Module K (OriginKernelQuotient a b) :=
  @Algebra.toModule K (OriginKernelQuotient a b) inferInstance inferInstance
    (originKernelBase a b).toAlgebra
-- Mathlib Dec 2026: `≃ₐ` and linear maps now search the scalar action on their own, and would
-- pick the quotient-module action; keep it the action of the literal coefficient algebra.
local instance (priority := high) originKernelExplicitSMul : SMul K (OriginKernelQuotient a b) :=
  (originKernelBase a b).toAlgebra.toSMul

def originKernelProductAlgEquiv :
    letI := (originKernelBase a b).toAlgebra
    OriginKernelQuotient a b ≃ₐ[K] K × K := by
  letI := (originKernelBase a b).toAlgebra
  apply AlgEquiv.ofCommutes (e := originKernelProductRingEquiv a b)
  intro r
  change (originKernelEvaluation a b (originKernelBase a b r),
    negativeOriginKernelEvaluation a b (originKernelBase a b r)) = (r, r)
  rw [originKernelEvaluation_base, negativeOriginKernelEvaluation_base]

theorem originKernelQuotient_finite :
    letI := (originKernelBase a b).toAlgebra
    Module.Finite K (OriginKernelQuotient a b) := by
  letI := (originKernelBase a b).toAlgebra
  exact Module.Finite.of_injective (originKernelProductAlgEquiv a b).toLinearMap
    (originKernelProductAlgEquiv a b).injective

theorem originKernelQuotient_finrank :
    letI := (originKernelBase a b).toAlgebra
    Module.finrank K (OriginKernelQuotient a b) = 2 := by
  letI := (originKernelBase a b).toAlgebra
  rw [(originKernelProductAlgEquiv a b).toLinearEquiv.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

#print axioms originKernelProductAlgEquiv
#print axioms originKernelQuotient_finite
#print axioms originKernelQuotient_finrank
end VasiuICM.DeuringThreeCandidate
