import RequestProject.Reuse.RingHomTensorSemilinearTargetExt
import RequestProject.Reuse.ScalarExtensionLinearization
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
  (F : P →ₛₗ[σ] P) (θ : W)

theorem verschiebungLinearization_comp_frobenius_of_readback :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
      (∀ x : P, V (F x) = θ • ringHomTensorTmul W W σ P 1 x) →
      V.comp (ringHomTensorLinearization W W σ P P F) =
        θ • (LinearMap.id : ringHomTensorCarrier W W σ P →ₗ[W] ringHomTensorCarrier W W σ P) := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V hV
  apply ringHomTensorSemilinearTarget_ext_tmul_one W W σ P W
    (ringHomTensorCarrier W W σ P) (RingHom.id W)
  intro x
  simp only [LinearMap.comp_apply, ringHomTensorLinearization_tmul,
    one_smul, LinearMap.smul_apply, LinearMap.id_apply]
  exact hV x

variable (Q : Submodule W P) (D : Q →ₛₗ[σ] P)
  (hD : Submodule.span W (Set.range D) = ⊤)
  (hFD : ∀ q : Q, F (q : P) = θ • D q)

include hD hFD in
theorem frobeniusLinearization_comp_verschiebung_of_readback :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
      (∀ q : Q, V (D q) = ringHomTensorTmul W W σ P 1 (q : P)) →
      (ringHomTensorLinearization W W σ P P F).comp V =
        θ • (LinearMap.id : P →ₗ[W] P) := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V hV
  apply LinearMap.ext_on_range hD
  intro q
  simp only [LinearMap.comp_apply, hV, ringHomTensorLinearization_tmul,
    one_smul, LinearMap.smul_apply, LinearMap.id_apply]
  exact hFD q

end VasiuICM
set_option pp.universes true
#check @VasiuICM.verschiebungLinearization_comp_frobenius_of_readback
#print axioms VasiuICM.verschiebungLinearization_comp_frobenius_of_readback
#check @VasiuICM.frobeniusLinearization_comp_verschiebung_of_readback
#print axioms VasiuICM.frobeniusLinearization_comp_verschiebung_of_readback
