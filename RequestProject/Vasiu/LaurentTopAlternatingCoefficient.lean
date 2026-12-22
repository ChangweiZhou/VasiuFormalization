import RequestProject.Vasiu.LaurentWeightAlternatingExactness
import Mathlib.LinearAlgebra.Determinant

/-! The literal top alternating coefficient has one determinant generator;
all coefficients with a permissible insertion vertex are boundaries. -/
noncomputable section
universe u
namespace VasiuICM
variable {R : Type u} [CommRing R] {m : ℕ}

theorem alternatingCech_top_boundary (k : Fin (m + 1))
    (c : LaurentAlternatingCochain R (m + 1) (m + 1)) :
    alternatingCechDifferential (alternatingCechInsert k c) = c := by
  have hz : alternatingCechDifferential c = 0 :=
    laurentAlternatingCochain_eq_zero_of_lt (Nat.lt_succ_self _) _
  have h := alternatingCech_insert_differential k c
  rw [hz] at h
  simpa [alternatingCechInsert] using! h

theorem alternating_top_tuple_det
    (c : LaurentAlternatingCochain R (m + 1) (m + 1))
    (v : Fin (m + 1) → Fin (m + 1)) :
    alternatingTupleEval c v = alternatingTupleEval c id *
      alternatingTupleEval (Pi.basisFun R (Fin (m + 1))).det v := by
  have h := AlternatingMap.eq_smul_basis_det (Pi.basisFun R (Fin (m + 1))) c
  have hv := congrArg (fun f : LaurentAlternatingCochain R (m + 1) (m + 1) =>
    alternatingTupleEval f v) h
  have hb : (Pi.basisFun R (Fin (m + 1)) : Fin (m + 1) → (Fin (m + 1) → R)) =
      fun i => Pi.single i 1 := by
    funext i
    simp only [Pi.basisFun_apply]
  rw [hb] at hv
  simpa [alternatingTupleEval,AlternatingMap.smul_apply,smul_eq_mul,Pi.basisFun_apply] using! hv

end VasiuICM
#print axioms VasiuICM.alternatingCech_top_boundary
#print axioms VasiuICM.alternating_top_tuple_det
