import RequestProject.Reuse.RingHomTensorScalarDescent
set_option pp.universes true
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uA uX uY uV
variable (R : Type uR) [CommRing R] (A : Type uA) [CommRing A] (c : R →+* A)
  (X : Type uX) [AddCommGroup X] [Module A X]
  (V : Type uV) [AddCommGroup V] [Module R V]
variable (Y : Type uY) [AddCommGroup Y] [Module A Y] (φ : X →ₗ[A] Y)

def consume_ringHomCompModuleTower :
  letI := c.toAlgebra;
  letI := Module.compHom X c;
  IsScalarTower R A X := ringHomCompModuleTower R A c X

def consume_ringHomTensorScalarDescent :
  letI := c.toAlgebra;
  letI := Module.compHom X c;
  letI := ringHomCompModuleTower R A c X;
  X ⊗[R] V ≃ₗ[A] X ⊗[A] (A ⊗[R] V) := ringHomTensorScalarDescent R A c X V

theorem consume_ringHomTensorScalarDescent_tmul :
  letI := c.toAlgebra;
  letI := Module.compHom X c;
  letI := ringHomCompModuleTower R A c X;
  ∀ (x : X) (v : V), ringHomTensorScalarDescent R A c X V (x ⊗ₜ[R] v) = x ⊗ₜ[A] ((1 : A) ⊗ₜ[R] v) := ringHomTensorScalarDescent_tmul R A c X V

theorem consume_ringHomTensorScalarDescent_natural :
  letI := c.toAlgebra;
  letI := Module.compHom X c;
  letI := ringHomCompModuleTower R A c X;
  letI := Module.compHom Y c;
  letI := ringHomCompModuleTower R A c Y;
  ∀ z : X ⊗[R] V,
    ringHomTensorScalarDescent R A c Y V (TensorProduct.map (φ.restrictScalars R) (LinearMap.id : V →ₗ[R] V) z) =
    TensorProduct.map φ (LinearMap.id : (A ⊗[R] V) →ₗ[A] (A ⊗[R] V)) (ringHomTensorScalarDescent R A c X V z) := ringHomTensorScalarDescent_natural R A c X V Y φ
end VasiuICM
