import RequestProject.Vasiu.DeuringThreeCandidateDiscriminant
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Unit factors for the actual Deuring coefficient formulas in the nodal branch.
The singular parameter condition is explicit; no geometric choice of torsion
point or good reduction is asserted. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem nodal_coefficient_units (a b : R)
    (hb : b ∈ IsLocalRing.maximalIdeal R)
    (hc : IsUnit (sourceCurve a b).c₄) :
    IsUnit a ∧ IsUnit (a ^ 3 - 27 * b) ∧ IsUnit (targetCurve a b).c₄ := by
  have ha : IsUnit a := by
    rw [source_cFour] at hc
    exact (IsUnit.mul_iff.mp hc).1
  have ha' : IsLocalRing.residue R a ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit a).mpr ha
  have hb' : IsLocalRing.residue R b = 0 :=
    (IsLocalRing.residue_eq_zero_iff b).mpr hb
  have hminus : IsUnit (a ^ 3 - 27 * b) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    simpa only [map_sub, map_pow, map_mul, hb', mul_zero, sub_zero] using! pow_ne_zero 3 ha'
  have hplus : IsUnit (a ^ 3 + 216 * b) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    simpa only [map_add, map_pow, map_mul, hb', mul_zero, add_zero] using! pow_ne_zero 3 ha'
  refine ⟨ha, hminus, ?_⟩
  rw [target_cFour]
  exact ha.mul hplus

#print axioms nodal_coefficient_units
end VasiuICM.DeuringThreeCandidate
