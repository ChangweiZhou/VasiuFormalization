import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section
open IsLocalRing
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [Algebra A B] [Module.FaithfullyFlat A B]

theorem faithfullyFlat_not_mem_maximalIdeal_pow
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (x : A) (n : ℕ) (hx : x ∉ maximalIdeal A ^ n) :
    algebraMap A B x ∉ maximalIdeal B ^ n := by
  intro h
  have he : (maximalIdeal A ^ n).map (algebraMap A B) = maximalIdeal B ^ n := by
    rw [Ideal.map_pow, hm]
  have hc : x ∈ ((maximalIdeal A ^ n).map (algebraMap A B)).comap (algebraMap A B) := by
    change algebraMap A B x ∈ (maximalIdeal A ^ n).map (algebraMap A B)
    rw [he]
    exact h
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hc
  exact hx hc
end VasiuICM
#print axioms VasiuICM.faithfullyFlat_not_mem_maximalIdeal_pow
