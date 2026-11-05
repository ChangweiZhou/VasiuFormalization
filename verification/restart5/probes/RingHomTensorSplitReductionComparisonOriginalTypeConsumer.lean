import RequestProject.Reuse.RingHomTensorSplitReductionComparison
noncomputable section
open TensorProduct
namespace RingHomTensorSplitReductionComparisonOriginalConsumer
open VasiuICM
variable (R S : Type*) [CommRing R] [CommRing S]
  (i : R →+* S) (ε : S →+* R) (hsplit : ε.comp i = RingHom.id R)
  (c : R →+* R) (hc : c = RingHom.id R)
  (P : Type*) [AddCommGroup P] [Module R P]
variable (T :
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorTargetModule R S i P;
    letI := ringHomTensorAddCommGroup R R c P;
    letI := ringHomTensorTargetModule R R c P;
    ringHomTensorCarrier R S i P →ₛₗ[ε] ringHomTensorCarrier R R c P)
  (hT : ∀ x : P, T (ringHomTensorTmul R S i P 1 x) = ringHomTensorTmul R R c P 1 x)

include hT
theorem consume_ringHomTensorSplitReduction_tmul (s : S) (x : P) :
    T (ringHomTensorTmul R S i P s x) = ringHomTensorTmul R R c P (ε s) x := by
  exact VasiuICM.ringHomTensorSplitReduction_tmul R S i ε c P T hT s x

theorem consume_ringHomTensorSplitReductionComparison (z : ringHomTensorCarrier R S i P) :
    letI := Module.compHom S i;
    ringHomTensorIdentityEquiv R c hc P (T z) =
      splitRingReductionTensorToModule R S i ε hsplit P z := by
  exact VasiuICM.ringHomTensorSplitReductionComparison R S i ε hsplit c hc P T hT z

include hc in
theorem consume_ringHomTensorSplitReduction_zero_iff (z : ringHomTensorCarrier R S i P) :
    letI := Module.compHom S i;
    letI := ringHomTensorAddCommGroup R R c P;
    T z = 0 ↔ splitRingReductionTensorToModule R S i ε hsplit P z = 0 := by
  exact VasiuICM.ringHomTensorSplitReduction_zero_iff R S i ε hsplit c hc P T hT z

end RingHomTensorSplitReductionComparisonOriginalConsumer
