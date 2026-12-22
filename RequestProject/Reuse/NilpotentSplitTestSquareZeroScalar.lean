import RequestProject.Reuse.NilpotentSplitTestMap
namespace VasiuNilpotentSplitTest
universe uA uX
variable (A : Type uA) [CommRing A] (X : Type uX) [NonUnitalCommRing X]
  [Module A X] [IsScalarTower A X X] [SMulCommClass A X X]
  (h2 : (RingHom.ker (augmentation A X)) ^ 2 = ⊥)
include h2 in
/-- The actual augmentation-square hypothesis forces the actual nonunital product to vanish. -/
theorem squareZero_mul_eq_zero (x y : X) : x * y = 0 := by
  have hx : (x : Unitization A X) ∈ RingHom.ker (augmentation A X) := rfl
  have hy : (y : Unitization A X) ∈ RingHom.ker (augmentation A X) := rfl
  have hm : (x : Unitization A X) * (y : Unitization A X) ∈
      (RingHom.ker (augmentation A X)) ^ 2 := by
    simpa only [pow_two] using! Ideal.mul_mem_mul hx hy
  rw [h2] at hm
  apply Unitization.inr_injective (R := A)
  calc
    ((x * y : X) : Unitization A X) = (x : Unitization A X) * (y : Unitization A X) :=
      Unitization.inr_mul A x y
    _ = 0 := Ideal.mem_bot.mp hm
    _ = ((0 : X) : Unitization A X) := rfl
/-- Scalar multiplication is an actual nonunital algebra map because the product is zero. -/
def squareZeroScalarMap (a : A) : X →ₙₐ[A] X where
  toFun := fun x => a • x
  map_zero' := smul_zero a
  map_add' := smul_add a
  map_mul' x y := by
    rw [squareZero_mul_eq_zero A X h2 x y, smul_zero,
      squareZero_mul_eq_zero A X h2 (a • x) (a • y)]
  map_smul' r x := smul_comm a r x
@[simp] theorem squareZeroScalarMap_apply (a : A) (x : X) :
    squareZeroScalarMap A X h2 a x = a • x := rfl
end VasiuNilpotentSplitTest
