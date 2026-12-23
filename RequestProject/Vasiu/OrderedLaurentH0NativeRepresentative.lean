import RequestProject.Vasiu.CochainZeroKernelRepresentative
import RequestProject.Vasiu.OrderedLaurentCompletedNativeH0

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 3000000

/-! Actual native H0 kernel-model inclusions are the canonical native
first-zero homology inclusions, before and after completion. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (n : ℤ) (I : Ideal R)

theorem orderedLaurentNativeH0KernelEquiv_inclusion :
    ModuleCat.ofHom ((LinearMap.ker (orderedLaurentWeightDifferential R N 1 n)).subtype.comp
      (orderedLaurentNativeH0KernelEquiv R N n).toLinearMap) =
      firstZeroHomologyInclusion ((orderedLaurentWeightCochainComplex R N n).sc 0)
        (by exact (orderedLaurentWeightCochainComplex R N n).shape _ _ (by simp)) := by
  exact cochainZeroKernelRepresentative (orderedLaurentWeightCochainComplex R N n)
    (by exact (orderedLaurentWeightCochainComplex R N n).shape _ _ (by simp))
    (by exact (orderedLaurentWeightCochainComplex R N n).shape _ _ (by simp))

theorem orderedLaurentCompletedNativeH0KernelEquiv_inclusion :
    ModuleCat.ofHom ((LinearMap.ker (AdicCompletion.map I (orderedLaurentWeightDifferential R N 1 n))).subtype.comp
      (orderedLaurentCompletedNativeH0KernelEquiv R N n I).toLinearMap) =
      firstZeroHomologyInclusion ((coefficientCompletedCochainComplex R I
        (orderedLaurentWeightCochainComplex R N n)).sc 0)
        (by exact (coefficientCompletedCochainComplex R I
          (orderedLaurentWeightCochainComplex R N n)).shape _ _ (by simp)) := by
  exact cochainZeroKernelRepresentative
    (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R N n))
    (by exact (coefficientCompletedCochainComplex R I
      (orderedLaurentWeightCochainComplex R N n)).shape _ _ (by simp))
    (by exact (coefficientCompletedCochainComplex R I
      (orderedLaurentWeightCochainComplex R N n)).shape _ _ (by simp))

end VasiuICM
#print axioms VasiuICM.orderedLaurentNativeH0KernelEquiv_inclusion
#print axioms VasiuICM.orderedLaurentCompletedNativeH0KernelEquiv_inclusion
