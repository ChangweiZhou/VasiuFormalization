import Mathlib.LinearAlgebra.TensorProduct.Tower
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uA uX uY uV
variable (R : Type uR) [CommRing R] (A : Type uA) [CommRing A] (c : R →+* A)
  (X : Type uX) [AddCommGroup X] [Module A X]
  (V : Type uV) [AddCommGroup V] [Module R V]
variable (Y : Type uY) [AddCommGroup Y] [Module A Y] (φ : X →ₗ[A] Y)

def ringHomCompModuleTower :
  letI := c.toAlgebra;
  letI := Module.compHom X c;
  IsScalarTower R A X := by
  letI := c.toAlgebra
  letI := Module.compHom X c
  exact ⟨fun r a x => (mul_smul (c r) a x)⟩

def ringHomTensorScalarDescent :
  letI := c.toAlgebra;
  letI := Module.compHom X c;
  letI := ringHomCompModuleTower R A c X;
  X ⊗[R] V ≃ₗ[A] X ⊗[A] (A ⊗[R] V) := by
  letI := c.toAlgebra
  letI := Module.compHom X c
  letI := ringHomCompModuleTower R A c X
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A X V).symm

theorem ringHomTensorScalarDescent_tmul :
  letI := c.toAlgebra;
  letI := Module.compHom X c;
  letI := ringHomCompModuleTower R A c X;
  ∀ (x : X) (v : V), ringHomTensorScalarDescent R A c X V (x ⊗ₜ[R] v) = x ⊗ₜ[A] ((1 : A) ⊗ₜ[R] v) := by
  letI := c.toAlgebra
  letI := Module.compHom X c
  letI := ringHomCompModuleTower R A c X
  intro x v
  rfl

theorem ringHomTensorScalarDescent_natural :
  letI := c.toAlgebra;
  letI := Module.compHom X c;
  letI := ringHomCompModuleTower R A c X;
  letI := Module.compHom Y c;
  letI := ringHomCompModuleTower R A c Y;
  ∀ z : X ⊗[R] V,
    ringHomTensorScalarDescent R A c Y V (TensorProduct.map (φ.restrictScalars R) (LinearMap.id : V →ₗ[R] V) z) =
    TensorProduct.map φ (LinearMap.id : (A ⊗[R] V) →ₗ[A] (A ⊗[R] V)) (ringHomTensorScalarDescent R A c X V z) := by
  letI := c.toAlgebra
  letI := Module.compHom X c
  letI := ringHomCompModuleTower R A c X
  letI := Module.compHom Y c
  letI := ringHomCompModuleTower R A c Y
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x v => rw [TensorProduct.map_tmul, ringHomTensorScalarDescent_tmul,
      ringHomTensorScalarDescent_tmul, TensorProduct.map_tmul]; rfl
  | add z w hz hw => simp only [map_add, hz, hw]

end VasiuICM
set_option pp.universes true
#check @VasiuICM.ringHomCompModuleTower
#print axioms VasiuICM.ringHomCompModuleTower
#check @VasiuICM.ringHomTensorScalarDescent
#print axioms VasiuICM.ringHomTensorScalarDescent
#check @VasiuICM.ringHomTensorScalarDescent_tmul
#print axioms VasiuICM.ringHomTensorScalarDescent_tmul
#check @VasiuICM.ringHomTensorScalarDescent_natural
#print axioms VasiuICM.ringHomTensorScalarDescent_natural
