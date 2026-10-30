import RequestProject.Vasiu.AmitsurCoefficientDifferentials
import Mathlib.RingTheory.Flat.Basic

/-! Coefficient inclusion commutes with the actual signed differentials. Flatness
reflects a degree-one cocycle from its image; no Hom exactness is used. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FaithfullyFlatAmitsurCoefficients
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
variable (f : M →ₗ[R] N)

theorem coefficientMap_differentialZero (x : S ⊗[R] M) :
    ((f.lTensor S).lTensor S) (differentialZero R S M x) =
      differentialZero R S N ((f.lTensor S) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s m => simp [differentialZero_tmul]

theorem coefficientMap_differentialOne (x : S ⊗[R] (S ⊗[R] M)) :
    (((f.lTensor S).lTensor S).lTensor S) (differentialOne R S M x) =
      differentialOne R S N (((f.lTensor S).lTensor S) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s x =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add,map_add,hx,hy]
    | tmul t m => simp [differentialOne_tmul]

theorem differentialOne_eq_zero_of_injective_coefficients [Module.Flat R S]
    (hf : Function.Injective f) (x : S ⊗[R] (S ⊗[R] M))
    (y : S ⊗[R] N)
    (hxy : ((f.lTensor S).lTensor S) x = differentialZero R S N y) :
    differentialOne R S M x = 0 := by
  have h0 := Module.Flat.lTensor_preserves_injective_linearMap (M := S) f hf
  have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := S) (f.lTensor S) h0
  have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := S) ((f.lTensor S).lTensor S) h1
  apply h2
  rw [map_zero,coefficientMap_differentialOne,hxy]
  exact congrArg (fun k : S ⊗[R] N →ₗ[R] S ⊗[R] (S ⊗[R] (S ⊗[R] N)) => k y)
    (differentialOne_comp_differentialZero R S N)

end VasiuICM.FaithfullyFlatAmitsurCoefficients
#print axioms VasiuICM.FaithfullyFlatAmitsurCoefficients.coefficientMap_differentialOne
#print axioms VasiuICM.FaithfullyFlatAmitsurCoefficients.differentialOne_eq_zero_of_injective_coefficients
