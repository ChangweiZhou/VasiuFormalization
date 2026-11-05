import RequestProject.Reuse.NilpotentSplitTestKernel
noncomputable section
namespace VasiuNilpotentSplitTest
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
/-- The exact row identifies its actual first algebra with the actual kernel. -/
def exactKernelRestriction : Z →ₙₐ[A] kernelAlgebra A X Y q :=
  NonUnitalAlgHom.codRestrict i (kernelAlgebra A X Y q) fun z => by
    change q (i z) ∈ (⊥ : NonUnitalSubalgebra A Y)
    apply NonUnitalAlgebra.mem_bot.mpr
    have hz : i z ∈ Set.range i := ⟨z, rfl⟩
    rw [hex] at hz
    exact hz
omit [IsScalarTower A Z Z] [SMulCommClass A Z Z] [IsScalarTower A X X] [SMulCommClass A X X] in
include hex in
theorem exactKernelRestriction_bijective (hi : Function.Injective i) :
    Function.Bijective (exactKernelRestriction A Z X Y i q hex) := by
  constructor
  · intro z w h
    exact hi (congrArg Subtype.val h)
  · intro x
    have hx : (x : X) ∈ Set.range i := by
      rw [hex]
      exact NonUnitalAlgebra.mem_bot.mp x.property
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, Subtype.ext hz⟩
def exactKernelInverse (hi : Function.Injective i) : kernelAlgebra A X Y q →ₙₐ[A] Z :=
  let e := Equiv.ofBijective (exactKernelRestriction A Z X Y i q hex)
    (exactKernelRestriction_bijective A Z X Y i q hex hi)
  NonUnitalAlgHom.inverse (exactKernelRestriction A Z X Y i q hex) e.symm
    e.left_inv e.right_inv
omit [IsScalarTower A Z Z] [SMulCommClass A Z Z] [IsScalarTower A X X] [SMulCommClass A X X] in
include hex in
theorem exactKernelInverse_left (hi : Function.Injective i) (z : Z) :
    exactKernelInverse A Z X Y i q hex hi (exactKernelRestriction A Z X Y i q hex z) = z :=
  (Equiv.ofBijective (exactKernelRestriction A Z X Y i q hex)
    (exactKernelRestriction_bijective A Z X Y i q hex hi)).left_inv z
omit [IsScalarTower A Z Z] [SMulCommClass A Z Z] [IsScalarTower A X X] [SMulCommClass A X X] in
include hex in
theorem exactKernelInverse_right (hi : Function.Injective i) (z : kernelAlgebra A X Y q) :
    exactKernelRestriction A Z X Y i q hex (exactKernelInverse A Z X Y i q hex hi z) = z :=
  (Equiv.ofBijective (exactKernelRestriction A Z X Y i q hex)
    (exactKernelRestriction_bijective A Z X Y i q hex hi)).right_inv z
omit [IsScalarTower A Z Z] [SMulCommClass A Z Z] [IsScalarTower A X X] [SMulCommClass A X X] in
include hex in
theorem subtype_comp_exactKernelRestriction :
    (NonUnitalSubalgebraClass.subtype (kernelAlgebra A X Y q)).comp
      (exactKernelRestriction A Z X Y i q hex) = i :=
  NonUnitalAlgHom.subtype_comp_codRestrict _ _ _
end VasiuNilpotentSplitTest
