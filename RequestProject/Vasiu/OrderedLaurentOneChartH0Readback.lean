import RequestProject.Vasiu.AdicCompletionZeroKernelReadback

noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (n : ℤ) (I : Ideal R)

theorem orderedLaurentOneChartH0KernelCompletionComparison_val
    (x : AdicCompletion I (LinearMap.ker (orderedLaurentWeightDifferential R 1 1 n))) :
    (orderedLaurentOneChartH0KernelCompletionComparison R n I x).val =
      AdicCompletion.map I (LinearMap.ker (orderedLaurentWeightDifferential R 1 1 n)).subtype x := by
  exact adicCompletion_zeroKernel_comparison_val I
    (orderedLaurentWeightDifferential R 1 1 n)
    (orderedLaurentWeightDifferential_top_zero R 1 n)
    (by rw [orderedLaurentWeightDifferential_top_zero, AdicCompletion.map_zero]) x

end VasiuICM
#print axioms VasiuICM.orderedLaurentOneChartH0KernelCompletionComparison_val
