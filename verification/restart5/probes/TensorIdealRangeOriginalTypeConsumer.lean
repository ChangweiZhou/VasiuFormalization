import RequestProject.Reuse.TensorIdealRange
noncomputable section
open TensorProduct
open VasiuICM
namespace TensorIdealRangeOriginalConsumer
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S] [Algebra R S]
  (P : Type uP) [AddCommGroup P] [Module R P] (I : Ideal S)
theorem originalType :
    LinearMap.range ((I.restrictScalars R).subtype.rTensor P) =
      (I • (⊤ : Submodule S (S ⊗[R] P))).restrictScalars R := by
  exact VasiuICM.tensorIdealRange R S P I
end TensorIdealRangeOriginalConsumer
