import RequestProject.Reuse.RelativeAdditiveOperatorTransport
noncomputable section
namespace RelativeAdditiveOperatorTransportOriginalConsumer
open VasiuICM
variable {R L P A : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup A] [Module R A]
variable (j : L →ₗ[R] P) (hj : Function.Injective j)
  (r : P →ₗ[R] A) (hr : LinearMap.range j = LinearMap.ker r)

def consume_relativeKernelEquiv : L ≃ₗ[R] LinearMap.ker r := by
  exact VasiuICM.relativeKernelEquiv j hj r hr

theorem consume_relativeKernelEquiv_apply (x : L) :
    (relativeKernelEquiv j hj r hr x : P) = j x := by
  exact VasiuICM.relativeKernelEquiv_apply j hj r hr x

theorem consume_relativeKernelEquiv_symm_apply (x : LinearMap.ker r) :
    j ((relativeKernelEquiv j hj r hr).symm x) = (x : P) := by
  exact VasiuICM.relativeKernelEquiv_symm_apply j hj r hr x

include hr in
theorem consume_relativeKernelEquiv_reduction_zero (x : L) : r (j x) = 0 := by
  exact VasiuICM.relativeKernelEquiv_reduction_zero j r hr x

variable (Q : Submodule R P) (F : P →+ P) (D : Q →+ P)
  (hF : ∀ x, r x = 0 → r (F x) = 0)
  (hD : ∀ q : Q, r (q : P) = 0 → r (D q) = 0)


def consume_relativeAdditiveOperator : L →+ L := by
  exact VasiuICM.relativeAdditiveOperator j hj r hr F hF

def consume_relativeHodgeAdditiveOperator : Q.comap j →+ L := by
  exact VasiuICM.relativeHodgeAdditiveOperator j hj r hr Q D hD

theorem consume_relativeAdditiveOperator_readback (x : L) :
    j (relativeAdditiveOperator j hj r hr F hF x) = F (j x) := by
  exact VasiuICM.relativeAdditiveOperator_readback j hj r hr F hF x

theorem consume_relativeHodgeAdditiveOperator_readback (q : Q.comap j) :
    j (relativeHodgeAdditiveOperator j hj r hr Q D hD q) = D ⟨j q, q.property⟩ := by
  exact VasiuICM.relativeHodgeAdditiveOperator_readback j hj r hr Q D hD q

theorem consume_relativeHodgeAdditiveOperator_sub_readback (q : Q.comap j) :
    j (relativeHodgeAdditiveOperator j hj r hr Q D hD q - (q : L)) =
      D ⟨j q, q.property⟩ - j q := by
  exact VasiuICM.relativeHodgeAdditiveOperator_sub_readback j hj r hr Q D hD q

end RelativeAdditiveOperatorTransportOriginalConsumer
