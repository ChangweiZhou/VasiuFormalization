import RequestProject.Reuse.NilpotentSplitTestSquareZeroScalar
import Mathlib.LinearAlgebra.TensorProduct.Basic
open TensorProduct
namespace VasiuNilpotentSplitTest
universe uA uX uV
variable (A : Type uA) [CommRing A] (X : Type uX) [NonUnitalCommRing X]
  [Module A X] [IsScalarTower A X X] [SMulCommClass A X X]
  (h2 : (RingHom.ker (augmentation A X)) ^ 2 = ⊥)
  (V : Type uV) [AddCommGroup V] [Module A V]
/-- The tensor map of the actual scalar algebra map is the canonical tensor scalar action. -/
theorem squareZeroScalarTensor_apply (a : A) (z : X ⊗[A] V) :
    TensorProduct.map
      ({ toFun := squareZeroScalarMap A X h2 a
         map_add' := (squareZeroScalarMap A X h2 a).map_add
         map_smul' := (squareZeroScalarMap A X h2 a).map_smul } : X →ₗ[A] X)
      (LinearMap.id : V →ₗ[A] V) z = a • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul x v =>
    simp only [TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply, squareZeroScalarMap_apply, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
end VasiuNilpotentSplitTest
