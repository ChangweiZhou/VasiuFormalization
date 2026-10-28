import RequestProject.Vasiu.OrderedLaurentCompletedNativeH0

/-! N=1 native H0 is the entire sole-chart fixed-weight term, since the
outgoing differential is zero. This is NOT an augmentation-surjectivity
argument and does not use the augmented top quotient. -/
noncomputable section
universe u
namespace VasiuICM

def linearKernelEquivOfZero {S M V : Type u} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup V] [Module S V]
    (g : M →ₗ[S] V) (hg : g = 0) : LinearMap.ker g ≃ₗ[S] M :=
  LinearEquiv.ofBijective (LinearMap.ker g).subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x,by rw [LinearMap.mem_ker, hg, LinearMap.zero_apply]⟩,rfl⟩⟩

variable (R : Type u) [CommRing R] (n : ℤ) (I : Ideal R)

def orderedLaurentOneChartH0KernelCompletionComparison :
    AdicCompletion I (LinearMap.ker (orderedLaurentWeightDifferential R 1 1 n)) ≃ₗ[AdicCompletion I R]
      LinearMap.ker (AdicCompletion.map I (orderedLaurentWeightDifferential R 1 1 n)) :=
  (AdicCompletion.congr I (linearKernelEquivOfZero
    (orderedLaurentWeightDifferential R 1 1 n) (orderedLaurentWeightDifferential_top_zero R 1 n))).trans
    (linearKernelEquivOfZero (AdicCompletion.map I (orderedLaurentWeightDifferential R 1 1 n))
      (by rw [orderedLaurentWeightDifferential_top_zero, AdicCompletion.map_zero])).symm

def orderedLaurentOneChartNativeH0CompletionComparison :
    AdicCompletion I ((orderedLaurentWeightCochainComplex R 1 n).homology 0) ≃ₗ[AdicCompletion I R]
      (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R 1 n)).homology 0 :=
  ((AdicCompletion.congr I (orderedLaurentNativeH0KernelEquiv R 1 n)).trans
    (orderedLaurentOneChartH0KernelCompletionComparison R n I)).trans
      (orderedLaurentCompletedNativeH0KernelEquiv R 1 n I).symm

end VasiuICM
#print axioms VasiuICM.orderedLaurentOneChartH0KernelCompletionComparison
#print axioms VasiuICM.orderedLaurentOneChartNativeH0CompletionComparison
