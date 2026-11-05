import RequestProject.Reuse.NilpotentSplitTestExactKernelIso
noncomputable section
open VasiuNilpotentSplitTest
namespace NilpotentSplitTestExactKernelIsoOriginalConsumer
universe uA uZ uX uY
variable (A : Type uA) [CommRing A]
  (Z : Type uZ) [NonUnitalCommRing Z] [Module A Z]
  [IsScalarTower A Z Z] [SMulCommClass A Z Z]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (i : Z →ₙₐ[A] X) (q : X →ₙₐ[A] Y)
  (hex : Set.range i = {x | q x = 0})
def exactKernelRestriction_originalType : Z →ₙₐ[A] kernelAlgebra A X Y q := by
  exact VasiuNilpotentSplitTest.exactKernelRestriction A Z X Y i q hex

omit [IsScalarTower A Z Z] [SMulCommClass A Z Z] [IsScalarTower A X X] [SMulCommClass A X X] in
theorem exactKernelRestriction_bijective_originalType (hi : Function.Injective i) :
    Function.Bijective (exactKernelRestriction A Z X Y i q hex) := by
  exact VasiuNilpotentSplitTest.exactKernelRestriction_bijective A Z X Y i q hex hi

def exactKernelInverse_originalType (hi : Function.Injective i) : kernelAlgebra A X Y q →ₙₐ[A] Z := by
  exact VasiuNilpotentSplitTest.exactKernelInverse A Z X Y i q hex hi

omit [IsScalarTower A Z Z] [SMulCommClass A Z Z] [IsScalarTower A X X] [SMulCommClass A X X] in
theorem exactKernelInverse_left_originalType (hi : Function.Injective i) (z : Z) :
    exactKernelInverse A Z X Y i q hex hi (exactKernelRestriction A Z X Y i q hex z) = z := by
  exact VasiuNilpotentSplitTest.exactKernelInverse_left A Z X Y i q hex hi z

omit [IsScalarTower A Z Z] [SMulCommClass A Z Z] [IsScalarTower A X X] [SMulCommClass A X X] in
theorem exactKernelInverse_right_originalType (hi : Function.Injective i) (z : kernelAlgebra A X Y q) :
    exactKernelRestriction A Z X Y i q hex (exactKernelInverse A Z X Y i q hex hi z) = z := by
  exact VasiuNilpotentSplitTest.exactKernelInverse_right A Z X Y i q hex hi z

omit [IsScalarTower A Z Z] [SMulCommClass A Z Z] [IsScalarTower A X X] [SMulCommClass A X X] in
theorem subtype_comp_exactKernelRestriction_originalType :
    (NonUnitalSubalgebraClass.subtype (kernelAlgebra A X Y q)).comp
      (exactKernelRestriction A Z X Y i q hex) = i := by
  exact VasiuNilpotentSplitTest.subtype_comp_exactKernelRestriction A Z X Y i q hex

end NilpotentSplitTestExactKernelIsoOriginalConsumer
