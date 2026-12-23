import RequestProject.Vasiu.OrderedLaurentAugmentationRetraction
import RequestProject.Vasiu.AdicCompletionKernelContraction

/-! Actual completion/kernel comparison for the free ordered Laurent H0
row when N>1, from its explicit polynomial augmentation contraction. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (n : ℤ) (I : Ideal R)

-- Mathlib v4.34: unifying the two completed differentials takes longer.
set_option maxHeartbeats 3000000 in
def orderedLaurentCompletedAugmentationKernelEquiv (hN : 1 < N) :
    AdicCompletion I (OrderedLaurentWeightTerm R N 0 n) ≃ₗ[AdicCompletion I R]
      LinearMap.ker (AdicCompletion.map I (orderedLaurentWeightDifferential R N 1 n)) :=
  adicCompletionKernelEquivOfContraction I
    (orderedLaurentWeightDifferential R N 0 n) (orderedLaurentWeightDifferential R N 1 n)
    (orderedLaurentWeightInsertion R N 0 n) (orderedLaurentWeightInsertion R N 1 n)
    (orderedLaurentWeightInsertion_augmentation_retraction R N n hN)
    ((add_comm _ _).trans (orderedLaurentWeightInsertion_homotopy R N 0 hN n))
    (by
      apply LinearMap.ext
      intro x
      exact orderedLaurentWeightDifferential_sq R N 0 n x)

@[simp] theorem orderedLaurentCompletedAugmentationKernelEquiv_val (hN : 1 < N)
    (x : AdicCompletion I (OrderedLaurentWeightTerm R N 0 n)) :
    (orderedLaurentCompletedAugmentationKernelEquiv R N n I hN x).val =
      AdicCompletion.map I (orderedLaurentWeightDifferential R N 0 n) x := rfl

def orderedLaurentH0KernelCompletionComparison (hN : 1 < N) :
    AdicCompletion I (LinearMap.ker (orderedLaurentWeightDifferential R N 1 n)) ≃ₗ[AdicCompletion I R]
      LinearMap.ker (AdicCompletion.map I (orderedLaurentWeightDifferential R N 1 n)) :=
  (AdicCompletion.congr I (orderedLaurentH0AugmentationEquiv (N := N) R n hN)).symm.trans
    (orderedLaurentCompletedAugmentationKernelEquiv R N n I hN)

end VasiuICM
#print axioms VasiuICM.orderedLaurentCompletedAugmentationKernelEquiv
#print axioms VasiuICM.orderedLaurentH0KernelCompletionComparison
