import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Regular.Basic

namespace VasiuICM

theorem quotient_regular_of_saturated (A : Type*) [CommRing A] (I : Ideal A) (E : A)
    (hE : ∀ f : A, E*f ∈ I → f ∈ I) : IsRegular (Ideal.Quotient.mk I E) := by
  have hl : IsLeftRegular (Ideal.Quotient.mk I E) := by
    intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only at h
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hE
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul,map_sub,mul_sub,h,sub_self]
  exact ⟨hl, fun x y h => hl (by simpa only [mul_comm] using! h)⟩

end VasiuICM
