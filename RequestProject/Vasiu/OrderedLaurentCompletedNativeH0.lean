import RequestProject.Vasiu.OrderedLaurentCompletedH0Kernel
import RequestProject.Vasiu.ProjectiveFormalFreeNativeH0
import RequestProject.Vasiu.CoefficientCompletionCochainFunctor

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 3000000

/-! Native free H0 completion comparison for N>1. The N=1 sole-chart case
is separate; no augmented quotient or vanishing is substituted for H0. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (n : ℤ) (I : Ideal R)

def orderedLaurentCompletedNativeH0KernelEquiv :
    (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R N n)).homology 0
      ≃ₗ[AdicCompletion I R]
    LinearMap.ker (AdicCompletion.map I (orderedLaurentWeightDifferential R N 1 n)) := by
  let K := coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R N n)
  let S := K.sc' 0 0 1
  let e := K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
  have hfzero : S.f = 0 := by
    exact K.shape 0 0 (by simp)
  have hg : S.g.hom = AdicCompletion.map I (orderedLaurentWeightDifferential R N 1 n) := by
    change ((coefficientCompletionFunctor R I).map
      ((orderedLaurentWeightCochainComplex R N n).d 0 (0+1))).hom = _
    rw [orderedLaurentWeightCochainComplex_d]
    rfl
  have e' : K.homology 0 ≃ₗ[AdicCompletion I R] LinearMap.ker S.g.hom :=
    (e ≪≫ (S.asIsoHomologyπ hfzero).symm ≪≫ S.moduleCatCyclesIso).toLinearEquiv
  simpa only [hg] using! e'

def orderedLaurentNativeH0CompletionComparison (hN : 1 < N) :
    AdicCompletion I ((orderedLaurentWeightCochainComplex R N n).homology 0) ≃ₗ[AdicCompletion I R]
      (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R N n)).homology 0 :=
  ((AdicCompletion.congr I (orderedLaurentNativeH0KernelEquiv R N n)).trans
    (orderedLaurentH0KernelCompletionComparison R N n I hN)).trans
      (orderedLaurentCompletedNativeH0KernelEquiv R N n I).symm

end VasiuICM
#print axioms VasiuICM.orderedLaurentCompletedNativeH0KernelEquiv
#print axioms VasiuICM.orderedLaurentNativeH0CompletionComparison
