import RequestProject.Vasiu.OrderedLaurentCompletedOneChartH0
import RequestProject.Vasiu.AdicCompletionKernelEquivReadback

/-! Canonical kernel-inclusion readbacks for the actual free H0 completion
comparisons. These identify the maps, not only abstract isomorphic modules. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (n : ℤ) (I : Ideal R)

theorem orderedLaurentH0KernelCompletionComparison_val (hN : 1 < N)
    (x : AdicCompletion I (LinearMap.ker (orderedLaurentWeightDifferential R N 1 n))) :
    (orderedLaurentH0KernelCompletionComparison R N n I hN x).val =
      AdicCompletion.map I (LinearMap.ker (orderedLaurentWeightDifferential R N 1 n)).subtype x := by
  change AdicCompletion.map I (orderedLaurentWeightDifferential R N 0 n)
    ((AdicCompletion.congr I (orderedLaurentH0AugmentationEquiv (N := N) R n hN)).symm x) = _
  exact adicCompletion_kernel_equiv_symm_factor I
    (orderedLaurentWeightDifferential R N 1 n)
    (orderedLaurentH0AugmentationEquiv (N := N) R n hN) x

end VasiuICM
#print axioms VasiuICM.orderedLaurentH0KernelCompletionComparison_val
