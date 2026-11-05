import RequestProject.Reuse.WittNilpotentKernelFrobenius
noncomputable section
universe uA
namespace WittKernelOriginalConsumer
open VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
theorem consume_wittQuotientKernel_coeff_mem (J : Ideal A) (w : WittVector p A)
    (hw : WittVector.map (Ideal.Quotient.mk J) w = 0) (i : ℕ) :
    w.coeff i ∈ J := by
  exact VasiuICM.wittQuotientKernel_coeff_mem p A J w hw i

theorem consume_wittQuotientKernel_frobenius_iterate_zero_of_bound
    (J : Ideal A) (N e : ℕ) (hJ : J ^ N = ⊥) (he : N ≤ p ^ e)
    (w : WittVector p A) (hw : WittVector.map (Ideal.Quotient.mk J) w = 0) :
    (WittVector.frobenius^[e]) w = 0 := by
  exact VasiuICM.wittQuotientKernel_frobenius_iterate_zero_of_bound p A J N e hJ he w hw

theorem consume_wittQuotientKernel_frobenius_iterate_zero
    (J : Ideal A) (N : ℕ) (hJ : J ^ N = ⊥)
    (w : WittVector p A) (hw : WittVector.map (Ideal.Quotient.mk J) w = 0) :
    (WittVector.frobenius^[N]) w = 0 := by
  exact VasiuICM.wittQuotientKernel_frobenius_iterate_zero p A J N hJ w hw

end WittKernelOriginalConsumer
