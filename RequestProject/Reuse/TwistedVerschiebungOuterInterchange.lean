import RequestProject.Reuse.TwistedCoefficientOuterFlatten
noncomputable section
namespace VasiuICM
universe uR uP
variable (R : Type uR) [CommRing R] (σ : R →+* R)
  (P : Type uP) [AddCommGroup P] [Module R P]
theorem twistedCoefficientOuterFlatten_step (n : ℕ) :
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
  ∀ (V : P →ₗ[R] (ringHomTensorCarrier R R σ P)) (z : (ringHomTensorCarrier R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P))),
    (twistedVerschiebungStep R σ P (twistedCoefficientPower R σ (n+1)) V) ((twistedCoefficientOuterFlatten R σ P n) z) =
      (twistedCoefficientOuterFlatten R σ P (n+1)) ((ringHomTensorMap R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P) (twistedVerschiebungStep R σ P (twistedCoefficientPower R σ n) V)) z) := by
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
  intro V z
  letI := σ.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a y =>
    letI := (twistedCoefficientPower R σ n).toAlgebra
    induction y using TensorProduct.induction_on with
    | zero => simp only [ringHomTensorTmul, TensorProduct.tmul_zero, map_zero]
    | add y y' hy hy' => simp only [ringHomTensorTmul, TensorProduct.tmul_add, map_add, hy, hy']
    | tmul b x =>
      change (twistedVerschiebungStep R σ P (twistedCoefficientPower R σ (n+1)) V) ((twistedCoefficientOuterFlatten R σ P n) (ringHomTensorTmul R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) a (ringHomTensorTmul R R (twistedCoefficientPower R σ n) P b x))) =
        (twistedCoefficientOuterFlatten R σ P (n+1)) ((ringHomTensorMap R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P) (twistedVerschiebungStep R σ P (twistedCoefficientPower R σ n) V)) (ringHomTensorTmul R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) a (ringHomTensorTmul R R (twistedCoefficientPower R σ n) P b x)))
      rw [twistedCoefficientOuterFlatten_tmul, ringHomTensorMap_tmul]
      change (ringHomTensorFlatten R R R σ (twistedCoefficientPower R σ (n+1)) P)
          (ringHomTensorTmul R R (twistedCoefficientPower R σ (n+1)) (ringHomTensorCarrier R R σ P) ((σ b)*a) (V x)) =
        (twistedCoefficientOuterFlatten R σ P (n+1)) (ringHomTensorTmul R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P) a ((ringHomTensorFlatten R R R σ (twistedCoefficientPower R σ n) P) (ringHomTensorTmul R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P) b (V x))))
      generalize V x = v
      letI := σ.toAlgebra
      induction v using TensorProduct.induction_on with
      | zero => simp only [ringHomTensorTmul, TensorProduct.tmul_zero, map_zero]
      | add v v' hv hv' =>
          simp only [ringHomTensorTmul, TensorProduct.tmul_add, map_add] at *
          exact congrArg₂ (fun a b => a + b) hv hv'
      | tmul c y =>
        change (ringHomTensorTmul R R (twistedCoefficientPower R σ (n+2)) P ((twistedCoefficientPower R σ (n+1)) c * ((σ b)*a)) y) =
          (twistedCoefficientOuterFlatten R σ P (n+1)) (ringHomTensorTmul R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P) a (ringHomTensorTmul R R (twistedCoefficientPower R σ (n+1)) P ((twistedCoefficientPower R σ n) c*b) y))
        rw [twistedCoefficientOuterFlatten_tmul]
        have hc : σ ((twistedCoefficientPower R σ n) c) = (twistedCoefficientPower R σ (n+1)) c :=
          congrArg (fun f : R →+* R => f c)
            (twistedCoefficientPower_commutes R R σ σ σ rfl n)
        simp only [map_mul, hc, mul_assoc]
end VasiuICM
set_option pp.universes true
#check @VasiuICM.twistedCoefficientOuterFlatten_step
#print axioms VasiuICM.twistedCoefficientOuterFlatten_step
