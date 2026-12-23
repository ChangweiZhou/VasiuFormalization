import RequestProject.Vasiu.OrderedLaurentH0NativeRepresentative
import RequestProject.Vasiu.OrderedLaurentH0CompletionReadbackPositive
import RequestProject.Vasiu.OrderedLaurentOneChartH0Readback
import RequestProject.Vasiu.AdicCompletionKernelComparisonInclusion

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 3000000

/-! Both actual free H0 completion comparisons satisfy the canonical native
homology inclusion square, the required input for H(theta) compatibility. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R]

lemma cochainZeroIncoming_eq_zero (K : CochainComplex (ModuleCat.{u} R) ℕ) : (K.sc 0).f = 0 := by
  change K.d ((ComplexShape.up ℕ).prev 0) 0 = 0
  exact K.shape _ _ (by simp)

variable (R) (N : ℕ) (n : ℤ) (I : Ideal R)

theorem orderedLaurentNativeH0CompletionComparison_inclusion (hN : 1 < N) :
    (orderedLaurentNativeH0CompletionComparison R N n I hN).toModuleIso.hom ≫
      firstZeroHomologyInclusion ((coefficientCompletedCochainComplex R I
        (orderedLaurentWeightCochainComplex R N n)).sc 0) (cochainZeroIncoming_eq_zero _) =
    (coefficientCompletionFunctor R I).map
      (firstZeroHomologyInclusion ((orderedLaurentWeightCochainComplex R N n).sc 0)
        (cochainZeroIncoming_eq_zero _)) := by
  rw [← orderedLaurentNativeH0KernelEquiv_inclusion R N n,
    ← orderedLaurentCompletedNativeH0KernelEquiv_inclusion R N n I]
  apply ModuleCat.hom_ext
  exact adicCompletionKernelComparison_inclusion I
    (orderedLaurentWeightDifferential R N 1 n)
    (orderedLaurentNativeH0KernelEquiv R N n)
    (orderedLaurentCompletedNativeH0KernelEquiv R N n I)
    (orderedLaurentH0KernelCompletionComparison R N n I hN)
    (orderedLaurentH0KernelCompletionComparison_val R N n I hN)

theorem orderedLaurentOneChartNativeH0CompletionComparison_inclusion :
    (orderedLaurentOneChartNativeH0CompletionComparison R n I).toModuleIso.hom ≫
      firstZeroHomologyInclusion ((coefficientCompletedCochainComplex R I
        (orderedLaurentWeightCochainComplex R 1 n)).sc 0) (cochainZeroIncoming_eq_zero _) =
    (coefficientCompletionFunctor R I).map
      (firstZeroHomologyInclusion ((orderedLaurentWeightCochainComplex R 1 n).sc 0)
        (cochainZeroIncoming_eq_zero _)) := by
  rw [← orderedLaurentNativeH0KernelEquiv_inclusion R 1 n,
    ← orderedLaurentCompletedNativeH0KernelEquiv_inclusion R 1 n I]
  apply ModuleCat.hom_ext
  exact adicCompletionKernelComparison_inclusion I
    (orderedLaurentWeightDifferential R 1 1 n)
    (orderedLaurentNativeH0KernelEquiv R 1 n)
    (orderedLaurentCompletedNativeH0KernelEquiv R 1 n I)
    (orderedLaurentOneChartH0KernelCompletionComparison R n I)
    (orderedLaurentOneChartH0KernelCompletionComparison_val R n I)

end VasiuICM
#print axioms VasiuICM.orderedLaurentNativeH0CompletionComparison_inclusion
#print axioms VasiuICM.orderedLaurentOneChartNativeH0CompletionComparison_inclusion
