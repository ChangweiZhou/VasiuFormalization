import RequestProject.Reuse.RingHomCoefficientTensorEquiv
noncomputable section
namespace VasiuICM
namespace RingHomCoefficientTensorEquivOriginalConsumer
open TensorProduct
universe uR uS uT uJ uK uP
variable (R : Type uR) (S : Type uS) (T : Type uT)
  [CommRing R] [CommRing S] [CommRing T]
  (i : R →+* S) (g : S →+* T)
  (J : Type uJ) [AddCommGroup J] [Module R J]
  (K : Type uK) [AddCommGroup K] [Module T K]
  (P : Type uP) [AddCommGroup P] [Module R P]

def ringHomCoefficientTensorEquiv_originalType :
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  ∀ _e : J ≃ₗ[R] K,
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  (J ⊗[R] P) ≃+ (K ⊗[S] ringHomTensorCarrier R S i P) := by
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  intro e
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  exact ringHomCoefficientTensorEquiv R S T i g J K P e

theorem ringHomCoefficientTensorEquiv_tmul_originalType :
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  ∀ e : J ≃ₗ[R] K,
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  ∀ (z : J) (x : P), ringHomCoefficientTensorEquiv R S T i g J K P e (z ⊗ₜ[R] x) =
    e z ⊗ₜ[S] ringHomTensorTmul R S i P 1 x := by
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  intro e
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  exact ringHomCoefficientTensorEquiv_tmul R S T i g J K P e

theorem ringHomCoefficientTensorEquiv_symm_tmul_originalType :
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  ∀ e : J ≃ₗ[R] K,
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  ∀ (z : K) (a : S) (x : P), (ringHomCoefficientTensorEquiv R S T i g J K P e).symm
    (z ⊗ₜ[S] ringHomTensorTmul R S i P a x) = e.symm (a • z) ⊗ₜ[R] x := by
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  intro e
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  exact ringHomCoefficientTensorEquiv_symm_tmul R S T i g J K P e

end RingHomCoefficientTensorEquivOriginalConsumer
end VasiuICM
