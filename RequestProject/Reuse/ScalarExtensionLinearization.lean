import RequestProject.Reuse.ScalarExtensionSemilinear

noncomputable section
namespace VasiuICM
open TensorProduct
variable (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S)
  (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  (Ψ : M →ₛₗ[f] N)

def scalarExtensionBalancedMap : S →+ M →+ N where
  toFun s := { toFun := fun m => s • Ψ m
               map_zero' := by simp
               map_add' := by intro m n; simp only [map_add, smul_add] }
  map_zero' := by ext m; exact zero_smul S (Ψ m)
  map_add' := by intro s t; ext m; exact add_smul s t (Ψ m)

theorem scalarExtensionBalancedMap_balance :
    letI := f.toAlgebra
    ∀ (r : R) (s : S) (m : M),
      scalarExtensionBalancedMap R S f M N Ψ (r • s) m =
      scalarExtensionBalancedMap R S f M N Ψ s (r • m) := by
  letI := f.toAlgebra
  intro r s m
  change (f r * s) • Ψ m = s • Ψ (r • m)
  rw [LinearMap.map_smulₛₗ, mul_smul, smul_comm (f r) s]

def ringHomTensorLinearizationAdd :
    letI := ringHomTensorAddCommGroup R S f M
    ringHomTensorCarrier R S f M →+ N := by
  letI := f.toAlgebra
  exact TensorProduct.liftAddHom (scalarExtensionBalancedMap R S f M N Ψ)
    (scalarExtensionBalancedMap_balance R S f M N Ψ)

theorem ringHomTensorLinearizationAdd_tmul (s : S) (m : M) :
    ringHomTensorLinearizationAdd R S f M N Ψ (ringHomTensorTmul R S f M s m) = s • Ψ m := rfl

def ringHomTensorLinearization :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    ringHomTensorCarrier R S f M →ₗ[S] N := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  refine { ringHomTensorLinearizationAdd R S f M N Ψ with map_smul' := ?_ }
  intro s z
  change ringHomTensorLinearizationAdd R S f M N Ψ (s • z) =
    s • ringHomTensorLinearizationAdd R S f M N Ψ z
  letI := f.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul t m =>
    rw [show s • (t ⊗ₜ[R] m) = (s*t) ⊗ₜ[R] m from
      ringHomTensorTarget_smul R S f M s t m]
    change (s*t) • Ψ m = s • (t • Ψ m)
    exact mul_smul s t (Ψ m)
  | add z w hz hw =>
    rw [smul_add, map_add, map_add, hz, hw, smul_add]

theorem ringHomTensorLinearization_tmul (s : S) (m : M) :
    ringHomTensorLinearization R S f M N Ψ (ringHomTensorTmul R S f M s m) = s • Ψ m := rfl

end VasiuICM
