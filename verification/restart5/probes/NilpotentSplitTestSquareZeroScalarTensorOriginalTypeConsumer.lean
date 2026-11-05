import RequestProject.Reuse.NilpotentSplitTestSquareZeroScalarTensor
open TensorProduct
open VasiuNilpotentSplitTest
namespace NilpotentSplitTestSquareZeroScalarTensorOriginalConsumer
universe uA uX uV
variable (A : Type uA) [CommRing A] (X : Type uX) [NonUnitalCommRing X]
  [Module A X] [IsScalarTower A X X] [SMulCommClass A X X]
  (h2 : (RingHom.ker (augmentation A X)) ^ 2 = ⊥)
  (V : Type uV) [AddCommGroup V] [Module A V]
theorem squareZeroScalarTensor_apply_originalType (a : A) (z : X ⊗[A] V) :
    TensorProduct.map
      ({ toFun := squareZeroScalarMap A X h2 a
         map_add' := (squareZeroScalarMap A X h2 a).map_add
         map_smul' := (squareZeroScalarMap A X h2 a).map_smul } : X →ₗ[A] X)
      (LinearMap.id : V →ₗ[A] V) z = a • z := by
  exact VasiuNilpotentSplitTest.squareZeroScalarTensor_apply A X h2 V a z
end NilpotentSplitTestSquareZeroScalarTensorOriginalConsumer
