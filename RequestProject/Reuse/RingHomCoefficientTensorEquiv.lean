import RequestProject.Reuse.RingHomScalarExtensionData
import Mathlib.LinearAlgebra.TensorProduct.Tower
noncomputable section
namespace VasiuICM
open TensorProduct
universe uR uS uT uJ uK uP
variable (R : Type uR) (S : Type uS) (T : Type uT)
  [CommRing R] [CommRing S] [CommRing T]
  (i : R →+* S) (g : S →+* T)
  (J : Type uJ) [AddCommGroup J] [Module R J]
  (K : Type uK) [AddCommGroup K] [Module T K]
  (P : Type uP) [AddCommGroup P] [Module R P]

def ringHomCoefficientTensorEquiv :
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
  letI := i.toAlgebra
  letI : IsScalarTower R S K := ⟨fun r s z => by
    change (g (i r * s)) • z = (g (i r)) • ((g s) • z)
    rw [map_mul, mul_smul]⟩
  exact (e.rTensor P).toAddEquiv.trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S K P).symm.toAddEquiv

theorem ringHomCoefficientTensorEquiv_tmul :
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
  letI := i.toAlgebra
  letI : IsScalarTower R S K := ⟨fun r s z => by
    change (g (i r * s)) • z = (g (i r)) • ((g s) • z)
    rw [map_mul, mul_smul]⟩
  intro z x
  rfl

theorem ringHomCoefficientTensorEquiv_symm_tmul :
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
  letI := i.toAlgebra
  letI : IsScalarTower R S K := ⟨fun r s z => by
    change (g (i r * s)) • z = (g (i r)) • ((g s) • z)
    rw [map_mul, mul_smul]⟩
  intro z a x
  rfl

end VasiuICM
