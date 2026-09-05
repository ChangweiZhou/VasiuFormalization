import RequestProject.Vasiu.StandardModularFineLevelThreeWeilPairing
import RequestProject.Vasiu.StandardModularFineLevelThreeGaloisComponents

namespace VasiuICM.StandardModularFineLevelThreeScheme

/-- The computed Miller value has the conjugate cyclotomic label, not the
label of the ordered determinant basis. No intrinsic pairing is asserted. -/
theorem millerValue_eq_conjugate_component
    (f : CoordinateRing →+* ℂ) {S : SecIdx} (hS : AdmissibleAux S) :
    f (weilPairing S) = complexComponent ((starRingEnd ℂ).comp f) := by
  rw [complexComponent_conj, weilPairing_of_admissible hS, map_pow]
  rfl

theorem millerValue_ne_ordered_component
    (f : CoordinateRing →+* ℂ) {S : SecIdx} (hS : AdmissibleAux S) :
    f (weilPairing S) ≠ complexComponent f := by
  rw [millerValue_eq_conjugate_component f hS]
  exact complexComponent_conj_ne f

example (f : CoordinateRing →+* ℂ) :
    f (weilPairing (Sum.inr (1, false))) ≠ complexComponent f :=
  millerValue_ne_ordered_component f admissible_S01

#print axioms millerValue_eq_conjugate_component
#print axioms millerValue_ne_ordered_component
end VasiuICM.StandardModularFineLevelThreeScheme
