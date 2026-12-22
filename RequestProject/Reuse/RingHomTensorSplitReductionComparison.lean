import RequestProject.Reuse.RingHomTensorIdentityEquiv
import RequestProject.Reuse.SplitRingReductionTensorKernel
import RequestProject.Reuse.RingHomScalarExtensionData

noncomputable section
open TensorProduct
namespace VasiuICM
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
/-- The generator specification and native semilinearity determine every pure tensor. -/
theorem ringHomTensorSplitReduction_tmul (s : S) (x : P) :
    T (ringHomTensorTmul R S i P s x) = ringHomTensorTmul R R c P (ε s) x := by
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorAddCommGroup R R c P
  letI := ringHomTensorTargetModule R R c P
  have hh := T.map_smulₛₗ s (ringHomTensorTmul R S i P 1 x)
  change T (ringHomTensorTmul R S i P (s * 1) x) =
    ε s • T (ringHomTensorTmul R S i P 1 x) at hh
  rw [hT] at hh
  change T (ringHomTensorTmul R S i P (s * 1) x) =
    ringHomTensorTmul R R c P (ε s * 1) x at hh
  simpa only [mul_one] using! hh

/-- Native canonical reduction agrees pointwise with the split tensor reduction after identity descent. -/
theorem ringHomTensorSplitReductionComparison (z : ringHomTensorCarrier R S i P) :
    letI := Module.compHom S i;
    ringHomTensorIdentityEquiv R c hc P (T z) =
      splitRingReductionTensorToModule R S i ε hsplit P z := by
  letI := i.toAlgebra
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorAddCommGroup R R c P
  letI := ringHomTensorTargetModule R R c P
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s x =>
    change ringHomTensorIdentityEquiv R c hc P (T (ringHomTensorTmul R S i P s x)) = _
    rw [ringHomTensorSplitReduction_tmul R S i ε c P T hT,
      ringHomTensorIdentityEquiv_tmul]
    rfl
  | add z w hz hw =>
    simp only [map_add, hz, hw]

include hc in
/-- The original native reduction vanishes exactly when the split reduction does. -/
theorem ringHomTensorSplitReduction_zero_iff (z : ringHomTensorCarrier R S i P) :
    letI := Module.compHom S i;
    letI := ringHomTensorAddCommGroup R R c P;
    T z = 0 ↔ splitRingReductionTensorToModule R S i ε hsplit P z = 0 := by
  letI := ringHomTensorAddCommGroup R R c P
  letI := ringHomTensorTargetModule R R c P
  rw [← ringHomTensorSplitReductionComparison R S i ε hsplit c hc P T hT z]
  exact (ringHomTensorIdentityEquiv R c hc P).map_eq_zero_iff.symm
end VasiuICM
