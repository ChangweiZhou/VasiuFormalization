import RequestProject.Reuse.LocalizedTensorComparison

/- L-linearity via the literal left K-leg. This installs
no C→L algebra and does not change either underlying ring. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace VasiuICM.LocalizedTensor
variable (D C L K B : Type*) [CommRing D] [CommRing C] [CommRing L]
  [CommRing K] [CommRing B]
  [Algebra D C] [Algebra D L] [Algebra D B] [Algebra C B] [IsScalarTower D C B]
  [Algebra L K] [Algebra D K] [IsScalarTower D L K]
  [Algebra C K] [IsScalarTower D C K]
  (s : D) [IsLocalization.Away s C]
  [IsLocalization.Away (algebraMap D L s) K]

def targetLAlgebra : Algebra L (K ⊗[C] B) :=
  ((Algebra.TensorProduct.includeLeft : K →ₐ[C] K ⊗[C] B).toRingHom.comp
    (algebraMap L K)).toAlgebra

def comparisonAlgEquiv :
    letI := targetLAlgebra C L K B
    -- Mathlib Dec 2026: `≃ₐ[L]` now takes the scalar actions by instance search, which finds
    -- the tensor product's own action instead of `targetLAlgebra`'s; name the algebra actions
    -- so that the statement keeps its meaning.
    @AlgEquiv L (L ⊗[D] B) (K ⊗[C] B) _ _ _ _ Algebra.toSMul Algebra.toSMul := by
  letI := targetLAlgebra C L K B
  exact AlgEquiv.ofCommutes (comparison D C L K B s) (comparison_left D C L K B s)
end VasiuICM.LocalizedTensor
#print axioms VasiuICM.LocalizedTensor.comparisonAlgEquiv
