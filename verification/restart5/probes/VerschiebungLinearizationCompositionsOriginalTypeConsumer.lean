import RequestProject.Reuse.VerschiebungLinearizationCompositions
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
  (F : P →ₛₗ[σ] P) (θ : W)

def consume_verschiebungLinearization_comp_frobenius_of_readback :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
      (∀ x : P, V (F x) = θ • ringHomTensorTmul W W σ P 1 x) →
      V.comp (ringHomTensorLinearization W W σ P P F) =
        θ • (LinearMap.id : ringHomTensorCarrier W W σ P →ₗ[W] ringHomTensorCarrier W W σ P) := verschiebungLinearization_comp_frobenius_of_readback W σ P F θ

variable (Q : Submodule W P) (D : Q →ₛₗ[σ] P)
  (hD : Submodule.span W (Set.range D) = ⊤)
  (hFD : ∀ q : Q, F (q : P) = θ • D q)

include hD hFD in
def consume_frobeniusLinearization_comp_verschiebung_of_readback :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
      (∀ q : Q, V (D q) = ringHomTensorTmul W W σ P 1 (q : P)) →
      (ringHomTensorLinearization W W σ P P F).comp V =
        θ • (LinearMap.id : P →ₗ[W] P) := frobeniusLinearization_comp_verschiebung_of_readback W σ P F θ Q D hD hFD

end VasiuICM
