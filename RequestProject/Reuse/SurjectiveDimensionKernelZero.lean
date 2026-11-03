import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

namespace VasiuICM
open scoped nonZeroDivisors

theorem surjective_dimension_two_injective (A B : Type*) [CommRing A] [IsDomain A]
    [CommRing B] (f : A →+* B) (hf : Function.Surjective f)
    (hA : ringKrullDim A ≤ 2) (hB : 2 ≤ ringKrullDim B) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).2
  intro a ha
  by_contra hne
  have hreg : a ∈ A⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hne
  have h := ringKrullDim_succ_le_of_surjective f hf hreg ha
  have hbad : (2 : WithBot ℕ∞) + 1 ≤ 2 :=
    (add_le_add hB (le_refl (1 : WithBot ℕ∞))).trans (h.trans hA)
  norm_num at hbad

end VasiuICM
