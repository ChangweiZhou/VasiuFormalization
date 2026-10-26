import RequestProject.Vasiu.CoinducedHomModule
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.TensorProduct.Basic

/-! Literal finite-free tensor/coinduced-dual comparison and its two tensor
actions. No generic trace or perfection assumption enters this construction. -/
noncomputable section
open TensorProduct
universe v
namespace VasiuICM
variable {P B : Type*} [CommRing P] [CommRing B] [Algebra P B]

def tensorCoinducedDual : (B ⊗[P] B) →ₗ[P] (CoHom P B P →ₗ[P] B) :=
  (dualTensorHom P (Module.Dual P B) B).comp
    (TensorProduct.map (Module.Dual.eval P B) LinearMap.id)

@[simp] theorem tensorCoinducedDual_tmul (a c : B) (φ : CoHom P B P) :
    tensorCoinducedDual (a ⊗ₜ[P] c) φ = φ a • c := rfl

theorem tensorCoinducedDual_bijective
    {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι P B) :
    Function.Bijective (tensorCoinducedDual (P := P) (B := B)) := by
  letI : Module.Free P B := Module.Free.of_basis b
  letI : Module.Finite P B := Module.Finite.of_basis b
  let E := (TensorProduct.congr (Module.evalEquiv P B) (LinearEquiv.refl P B)).trans
    (dualTensorHomEquivOfBasis (N := B) b.dualBasis)
  exact E.bijective

theorem tensorCoinducedDual_left_mul (a : B) (z : B ⊗[P] B) (φ : CoHom P B P) :
    tensorCoinducedDual ((a ⊗ₜ[P] 1)*z) φ = tensorCoinducedDual z (a • φ) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [mul_zero,map_zero,LinearMap.zero_apply]
  | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        tensorCoinducedDual_tmul,CoHom.smul_apply]
  | add x y hx hy =>
      simp only [mul_add,map_add,LinearMap.add_apply,hx,hy]

theorem tensorCoinducedDual_right_mul (a : B) (z : B ⊗[P] B) (φ : CoHom P B P) :
    tensorCoinducedDual ((1 ⊗ₜ[P] a)*z) φ = a * tensorCoinducedDual z φ := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [mul_zero,map_zero,LinearMap.zero_apply]
  | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,tensorCoinducedDual_tmul]
      exact (mul_smul_comm (φ c) a d).symm
  | add x y hx hy =>
      simp only [mul_add,map_add,LinearMap.add_apply,hx,hy]

theorem tensorCoinducedDual_mul_eq_basis_sum
    {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι P B)
    (z : B ⊗[P] B) :
    Algebra.TensorProduct.lmul' P z =
      ∑ i, b i * tensorCoinducedDual z (CoHom.of (b.coord i)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
      simp only [Algebra.TensorProduct.lmul'_apply_tmul,tensorCoinducedDual_tmul,CoHom.of_apply]
      calc
        a*c = (∑ i, b.repr a i • b i)*c := congrArg (fun x : B => x*c) (b.sum_repr a).symm
        _ = ∑ i, (b.repr a i • b i)*c := by rw [Finset.sum_mul]
        _ = ∑ i, b i * (b.coord i a • c) := by
          apply Finset.sum_congr rfl
          intro i hi
          change (b.repr a i • b i)*c = b i*(b.repr a i • c)
          rw [smul_mul_assoc,mul_smul_comm]
  | add x y hx hy =>
      simp only [map_add,LinearMap.add_apply,mul_add,Finset.sum_add_distrib,hx,hy]

end VasiuICM
#print axioms VasiuICM.tensorCoinducedDual_bijective
#print axioms VasiuICM.tensorCoinducedDual_mul_eq_basis_sum

