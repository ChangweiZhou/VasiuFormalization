import RequestProject.Vasiu.PartialLaurentLinearInsertion

/-! The actual finite-support insertion identity below the top tuple
length, on all cochains (not only cocycles). This is the bounded homotopy
identity that can later be transported by linear completion. -/
noncomputable section
universe u
namespace VasiuICM
variable {N m : ℕ} (R : Type u) [CommRing R]

theorem partialLaurentTupleInsertion_homotopy (hm : m+1 < N)
    (s : PartialLaurentTupleTerm (N := N) R (m+1)) (v : Fin (m+1) → Fin N) :
    partialLaurentTupleInsertion R (partialLaurentTupleDifferential R s) v +
      partialLaurentTupleDifferential R (partialLaurentTupleInsertion R s) v = s v := by
  classical
  apply partialLaurent_coefficients_ext
  intro e
  change (partialLaurentCoefficientLinear R _ e)
    (partialLaurentTupleInsertion R (partialLaurentTupleDifferential R s) v +
      partialLaurentTupleDifferential R (partialLaurentTupleInsertion R s) v) = _
  rw [map_add]
  simp only [partialLaurentCoefficientLinear_apply, partialLaurentTupleInsertion_coefficient,
    partialLaurentTupleDifferential_coefficient]
  by_cases he : ∃ k, 0 ≤ e k
  · simp only [partialLaurentInsertionCoefficient, dif_pos he, partialLaurentTupleDifferential_coefficient]
    exact tupleCech_insert_differential (Classical.choose he)
      (fun w => partialLaurentCoefficient R (tupleCoordinateSet w) e (s w)) v
  · simp only [partialLaurentInsertionCoefficient, dif_neg he]
    rw [partialLaurentCoefficient_allNegative_zero R hm v (s v) e he]
    simp [tupleCechDifferential]

end VasiuICM
#print axioms VasiuICM.partialLaurentTupleInsertion_homotopy
