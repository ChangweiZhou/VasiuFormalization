import RequestProject.Reuse.NilpotentSplitTestSquareZeroScalar
open VasiuNilpotentSplitTest
namespace NilpotentSplitTestSquareZeroScalarOriginalConsumer
universe uA uX
variable (A : Type uA) [CommRing A] (X : Type uX) [NonUnitalCommRing X]
  [Module A X] [IsScalarTower A X X] [SMulCommClass A X X]
  (h2 : (RingHom.ker (augmentation A X)) ^ 2 = ⊥)
include h2 in
theorem squareZero_mul_eq_zero_originalType (x y : X) : x * y = 0 :=
  VasiuNilpotentSplitTest.squareZero_mul_eq_zero A X h2 x y
def squareZeroScalarMap_originalType (a : A) : X →ₙₐ[A] X :=
  VasiuNilpotentSplitTest.squareZeroScalarMap A X h2 a
theorem squareZeroScalarMap_apply_originalType (a : A) (x : X) :
    VasiuNilpotentSplitTest.squareZeroScalarMap A X h2 a x = a • x :=
  VasiuNilpotentSplitTest.squareZeroScalarMap_apply A X h2 a x
end NilpotentSplitTestSquareZeroScalarOriginalConsumer
