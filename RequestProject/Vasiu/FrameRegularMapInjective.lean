import RequestProject.Vasiu.FrameCokernelCoordinates
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-! # Regular frame coefficients give injective actual maps -/

noncomputable section
universe u v
open nonZeroDivisors

namespace VasiuICM

variable {C : Type u} [CommRing C] {M : Type v} [AddCommGroup M] [Module C M]

/-- The actual map is injective when its coefficient in a frame is regular. -/
theorem frameMap_injective_of_regular (e : C ≃ₗ[C] M)
    (φ : C →ₗ[C] M) (t : C) (ht : t ∈ nonZeroDivisors C)
    (h : φ 1 = e t) : Function.Injective φ := by
  have hf (a : C) : φ a = e (a * t) := by
    rw [linearMap_eq_toSpanSingleton φ, h]
    change a • e t = e (a • t)
    exact (e.map_smul a t).symm
  intro a b hab
  have hm : a * t = b * t := e.injective (by simpa only [hf] using! hab)
  apply sub_eq_zero.mp
  exact (mem_nonZeroDivisors_iff_right.mp ht) (a - b)
    (by rw [sub_mul, hm, sub_self])

end VasiuICM

#print axioms VasiuICM.frameMap_injective_of_regular
