import RequestProject.Reuse.TwistedVerschiebungOuterInterchange
import RequestProject.Reuse.TwistedVerschiebungIterationCoherence
noncomputable section
namespace VasiuICM
universe uR uP
variable (R : Type uR) [CommRing R] (σ : R →+* R)
  (P : Type uP) [AddCommGroup P] [Module R P]
theorem twistedVerschiebungIterate_succ_outer :
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  ∀ (V : P →ₗ[R] (ringHomTensorCarrier R R σ P)) (n : ℕ),
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  ∀ x : P,
    (twistedVerschiebungIterate R σ P V (n+1)) x = (twistedCoefficientOuterFlatten R σ P n) ((ringHomTensorMap R R σ P (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) (twistedVerschiebungIterate R σ P V n)) (V x)) := by
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  intro V n
  induction n with
  | zero =>
      letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ 0) P
      letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ 0) P
      letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ 0) P)
      letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ 0) P)
      letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ 0)) P
      letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ 0)) P
      letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (0+1)) P
      letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (0+1)) P
      intro x
      rw [twistedVerschiebungIterate_one]
      generalize V x = v
      letI := σ.toAlgebra
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add v v' hv hv' =>
          simp only [map_add]
          exact congrArg₂ (fun a b => a + b) hv hv'
      | tmul a x =>
        change (ringHomTensorTmul R R σ P a x) = (twistedCoefficientOuterFlatten R σ P 0) (ringHomTensorTmul R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ 0) P) a (ringHomTensorTmul R R (twistedCoefficientPower R σ 0) P 1 x))
        rw [twistedCoefficientOuterFlatten_tmul]
        simp only [map_one, one_mul]
        rfl
  | succ n ih =>
      letI := ringHomTensorAddCommGroup R R σ P
      letI := ringHomTensorTargetModule R R σ P
      letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
      letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
      letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
      letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
      letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
      letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
      letI := ringHomTensorAddCommGroup R R ((twistedCoefficientPower R σ n).comp σ) P
      letI := ringHomTensorTargetModule R R ((twistedCoefficientPower R σ n).comp σ) P
      letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
      letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
      letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
      letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
      letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P)
      letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P)
      letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ (n+1))) P
      letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ (n+1))) P
      letI := ringHomTensorAddCommGroup R R ((twistedCoefficientPower R σ (n+1)).comp σ) P
      letI := ringHomTensorTargetModule R R ((twistedCoefficientPower R σ (n+1)).comp σ) P
      letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) (ringHomTensorCarrier R R σ P)
      letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) (ringHomTensorCarrier R R σ P)
      letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+2)) P
      letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+2)) P
      letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+2)) P)
      letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+2)) P)
      letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ (n+2))) P
      letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ (n+2))) P
      letI := ringHomTensorAddCommGroup R R ((twistedCoefficientPower R σ (n+2)).comp σ) P
      letI := ringHomTensorTargetModule R R ((twistedCoefficientPower R σ (n+2)).comp σ) P
      letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+2)) (ringHomTensorCarrier R R σ P)
      letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+2)) (ringHomTensorCarrier R R σ P)
      intro x
      rw [twistedVerschiebungIterate_succ, ih, twistedCoefficientOuterFlatten_step]
      apply congrArg (twistedCoefficientOuterFlatten R σ P (n+1))
      generalize V x = v
      letI := σ.toAlgebra
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add v v' hv hv' =>
          simp only [map_add]
          exact congrArg₂ (fun a b => a + b) hv hv'
      | tmul a y =>
        rfl

theorem twistedVerschiebungIterate_succ_outer_linear :
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  ∀ (V : P →ₗ[R] (ringHomTensorCarrier R R σ P)) (n : ℕ),
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  (twistedVerschiebungIterate R σ P V (n+1)) = (twistedCoefficientOuterFlatten R σ P n).toLinearMap.comp ((ringHomTensorMap R R σ P (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) (twistedVerschiebungIterate R σ P V n)).comp V) := by
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  intro V n
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  apply LinearMap.ext
  intro x
  exact twistedVerschiebungIterate_succ_outer R σ P V n x
end VasiuICM
set_option pp.universes true
#check @VasiuICM.twistedVerschiebungIterate_succ_outer
#print axioms VasiuICM.twistedVerschiebungIterate_succ_outer
#check @VasiuICM.twistedVerschiebungIterate_succ_outer_linear
#print axioms VasiuICM.twistedVerschiebungIterate_succ_outer_linear
