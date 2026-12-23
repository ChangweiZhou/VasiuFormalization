import RequestProject.Vasiu.OrderedLaurentCompletedNativeTop
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 3000000

/-! Canonical completed positive-top comparison on scalar multiples of
original quotient classes. This is the pure-tensor representative input
for identifying the actual tensor-to-completion homology map. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R) (q : ℕ) (n : ℤ)

theorem orderedLaurentPositiveTopCompletionComparison_pureClass
    (r : AdicCompletion I R) (z : OrderedLaurentWeightTerm R (q+2) (q+2) n) :
    orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I
      (orderedLaurentPositiveTopCompletionComparison R q n I
        (r • AdicCompletion.of I _
          ((orderedLaurentPositiveTopHomologyQuotientEquiv R q n).symm
            (Submodule.Quotient.mk z)))) =
      Submodule.Quotient.mk (r • AdicCompletion.of I _ z) := by
  have h := orderedLaurentPositiveTopCompletionComparison_quotient_readback R q n I
    (r • AdicCompletion.of I _ z)
  rw [map_smul,AdicCompletion.map_of,AdicCompletion.congr_symm_apply,
    map_smul,AdicCompletion.map_of] at h
  exact h

theorem orderedLaurentPositiveTopCompletionComparison_tensorClass
    (r : AdicCompletion I R) (z : OrderedLaurentWeightTerm R (q+2) (q+2) n) :
    orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I
      (orderedLaurentPositiveTopCompletionComparison R q n I
        (AdicCompletion.ofTensorProduct I _
          (r ⊗ₜ[R] (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).symm
            (Submodule.Quotient.mk z)))) =
      Submodule.Quotient.mk (AdicCompletion.ofTensorProduct I _ (r ⊗ₜ[R] z)) := by
  rw [AdicCompletion.ofTensorProduct_tmul,AdicCompletion.ofTensorProduct_tmul]
  exact orderedLaurentPositiveTopCompletionComparison_pureClass R I q n r z

end VasiuICM
#print axioms VasiuICM.orderedLaurentPositiveTopCompletionComparison_pureClass
#print axioms VasiuICM.orderedLaurentPositiveTopCompletionComparison_tensorClass
