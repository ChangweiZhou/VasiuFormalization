import RequestProject.Reuse.MixedTwistScalarExtensionPowers
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f)
  (P : Type uP) [AddCommGroup P] [Module R P]
theorem mixedTwistScalarExtensionPower_step :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f
  ∀ (VR : P →ₗ[R] (ringHomTensorCarrier R R σ P)) (VS : (ringHomTensorCarrier R S f P) →ₗ[S] (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P))),
    (∀ x : P, VS (ringHomTensorTmul R S f P 1 x) = (mixedTwistScalarExtension R S f σ τ hcomm P) (VR x)) →
  ∀ n : ℕ,
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P))
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P))
  letI := ringHomTensorAddCommGroup R R ((twistedCoefficientPower R σ n).comp σ) P
  letI := ringHomTensorTargetModule R R ((twistedCoefficientPower R σ n).comp σ) P
  letI := ringHomTensorAddCommGroup S S ((twistedCoefficientPower S τ n).comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S ((twistedCoefficientPower S τ n).comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ (n+1)) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ (n+1)) (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ (n+1)) (ringHomTensorCarrier R S f P)) f
  ∀ z : (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P), (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)) ((twistedVerschiebungStep R σ P (twistedCoefficientPower R σ n) VR) z) = (twistedVerschiebungStep S τ (ringHomTensorCarrier R S f P) (twistedCoefficientPower S τ n) VS) ((mixedTwistScalarExtensionPower R S f σ τ hcomm P n) z) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f
  intro VR VS hV n
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P)
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P))
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P))
  letI := ringHomTensorAddCommGroup R R ((twistedCoefficientPower R σ n).comp σ) P
  letI := ringHomTensorTargetModule R R ((twistedCoefficientPower R σ n).comp σ) P
  letI := ringHomTensorAddCommGroup S S ((twistedCoefficientPower S τ n).comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S ((twistedCoefficientPower S τ n).comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ (n+1)) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ (n+1)) (ringHomTensorCarrier R S f P)
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ (n+1)) (ringHomTensorCarrier R S f P)) f
  intro z
  letI := (twistedCoefficientPower R σ n).toAlgebra
  induction z using TensorProduct.induction_on with
  | zero =>
      rw [(twistedVerschiebungStep R σ P (twistedCoefficientPower R σ n) VR).map_zero, (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)).map_zero, (mixedTwistScalarExtensionPower R S f σ τ hcomm P n).map_zero, (twistedVerschiebungStep S τ (ringHomTensorCarrier R S f P) (twistedCoefficientPower S τ n) VS).map_zero]
  | add z z' hz hz' =>
      rw [(twistedVerschiebungStep R σ P (twistedCoefficientPower R σ n) VR).map_add, (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)).map_add, (mixedTwistScalarExtensionPower R S f σ τ hcomm P n).map_add, (twistedVerschiebungStep S τ (ringHomTensorCarrier R S f P) (twistedCoefficientPower S τ n) VS).map_add]
      exact congrArg₂ (fun a b => a + b) hz hz'
  | tmul a x =>
      change (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)) ((twistedVerschiebungStep R σ P (twistedCoefficientPower R σ n) VR) (ringHomTensorTmul R R (twistedCoefficientPower R σ n) P a x)) =
        (twistedVerschiebungStep S τ (ringHomTensorCarrier R S f P) (twistedCoefficientPower S τ n) VS) ((mixedTwistScalarExtensionPower R S f σ τ hcomm P n) (ringHomTensorTmul R R (twistedCoefficientPower R σ n) P a x))
      rw [twistedVerschiebungStep_tmul, mixedTwistScalarExtensionPower_tmul,
        twistedVerschiebungStep_tmul, hV]
      have hflat : ∀ u : (ringHomTensorCarrier R R σ P), (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)) ((ringHomTensorFlatten R R R σ (twistedCoefficientPower R σ n) P) (ringHomTensorTmul R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P) a u)) =
          (ringHomTensorFlatten S S S τ (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) (ringHomTensorTmul S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) (f a) ((mixedTwistScalarExtension R S f σ τ hcomm P) u)) := by
        intro u
        letI := σ.toAlgebra
        induction u using TensorProduct.induction_on with
        | zero =>
            simp only [ringHomTensorTmul, TensorProduct.tmul_zero, (mixedTwistScalarExtension R S f σ τ hcomm P).map_zero]
            rw [(ringHomTensorFlatten R R R σ (twistedCoefficientPower R σ n) P).map_zero, (ringHomTensorFlatten S S S τ (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)).map_zero, (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)).map_zero]
        | add u v hu hv =>
            simp only [ringHomTensorTmul, TensorProduct.tmul_add, (mixedTwistScalarExtension R S f σ τ hcomm P).map_add] at *
            rw [(ringHomTensorFlatten R R R σ (twistedCoefficientPower R σ n) P).map_add, (ringHomTensorFlatten S S S τ (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)).map_add, (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)).map_add]
            exact congrArg₂ (fun a b => a + b) hu hv
        | tmul c y =>
            change (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)) ((ringHomTensorFlatten R R R σ (twistedCoefficientPower R σ n) P) (ringHomTensorTmul R R (twistedCoefficientPower R σ n) (ringHomTensorCarrier R R σ P) a (ringHomTensorTmul R R σ P c y))) =
              (ringHomTensorFlatten S S S τ (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) (ringHomTensorTmul S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) (f a) ((mixedTwistScalarExtension R S f σ τ hcomm P) (ringHomTensorTmul R R σ P c y)))
            rw [ringHomTensorFlatten_tmul, mixedTwistScalarExtension_tmul,
              ringHomTensorFlatten_tmul]
            change (mixedTwistScalarExtensionPower R S f σ τ hcomm P (n+1)) (ringHomTensorTmul R R (twistedCoefficientPower R σ (n+1)) P ((twistedCoefficientPower R σ n) c * a) y) = _
            rw [mixedTwistScalarExtensionPower_tmul]
            have hc : f ((twistedCoefficientPower R σ n) c) = (twistedCoefficientPower S τ n) (f c) :=
              congrArg (fun g : R →+* S => g c) (twistedCoefficientPower_commutes R S f σ τ hcomm n)
            rw [map_mul, hc]
            rfl
      exact hflat (VR x)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.mixedTwistScalarExtensionPower_step
#print axioms VasiuICM.mixedTwistScalarExtensionPower_step
