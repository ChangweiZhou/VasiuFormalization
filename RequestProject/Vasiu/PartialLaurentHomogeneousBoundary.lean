import RequestProject.Vasiu.PartialLaurentTupleCocycleBoundary
import RequestProject.Vasiu.PartialLaurentWeightGrading

/-! The actual finite-support preimage keeps the SAME integer weight.
This includes coherent twists without replacing weight-zero by all sections. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable {N : ℕ} (R : Type u) [CommRing R]

theorem partialLaurentCoefficient_weight_of_ne_zero
    (J : Finset (Fin N)) (n : ℤ) (p : PartialLaurentRing N J R)
    (hp : p ∈ partialLaurentWeightComponent N J R n)
    (e : Fin N → ℤ) (he : partialLaurentCoefficient R J e p ≠ 0) :
    (∑ i, e i) = n := by
  classical
  by_cases ha : e ∈ partialLaurentExponent N J
  · -- Mathlib v4.34: Laurent rings are a structure; read coefficients through `.coeff`.
    have hcoeff : p.coeff ⟨e,ha⟩ ≠ 0 := by
      rwa [partialLaurentCoefficient_admissible R J ⟨e,ha⟩ p] at he
    exact hp ⟨e,ha⟩ (Finsupp.mem_support_iff.mpr hcoeff)
  · exact False.elim (he (partialLaurentCoefficient_zero_of_not_mem R J e p ha))

theorem partialLaurentInsertionCoefficient_weight_of_ne_zero {m : ℕ}
    (s : ∀ v : Fin (m + 1) → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (n : ℤ) (hs : ∀ v, s v ∈ partialLaurentWeightComponent N (tupleCoordinateSet v) R n)
    (e : Fin N → ℤ) (v : Fin m → Fin N)
    (he : partialLaurentInsertionCoefficient R s e v ≠ 0) : (∑ i, e i) = n := by
  classical
  unfold partialLaurentInsertionCoefficient at he
  split_ifs at he with ha
  · exact partialLaurentCoefficient_weight_of_ne_zero R _ n _ (hs _) e he
  · exact False.elim (he rfl)

theorem exists_partialLaurent_homogeneous_cocycle_boundary {m : ℕ} (hm : m + 1 < N)
    (s : ∀ v : Fin (m + 1) → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (n : ℤ) (hs : ∀ v, s v ∈ partialLaurentWeightComponent N (tupleCoordinateSet v) R n)
    (hz : ∀ v, partialLaurentTupleDifferential R s v = 0) :
    ∃ b : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R,
      (∀ v, partialLaurentTupleDifferential R b v = s v) ∧
      (∀ v, b v ∈ partialLaurentWeightComponent N (tupleCoordinateSet v) R n) := by
  obtain ⟨b,hb,hcoeff⟩ := exists_partialLaurent_tuple_cocycle_boundary R hm s hz
  refine ⟨b,hb,?_⟩
  intro v e he
  have hne : partialLaurentCoefficient R (tupleCoordinateSet v) e.val (b v) ≠ 0 := by
    rw [partialLaurentCoefficient_admissible]
    exact Finsupp.mem_support_iff.mp he
  rw [hcoeff] at hne
  exact partialLaurentInsertionCoefficient_weight_of_ne_zero R s n hs e.val v hne

end VasiuICM
#print axioms VasiuICM.partialLaurentCoefficient_weight_of_ne_zero
#print axioms VasiuICM.exists_partialLaurent_homogeneous_cocycle_boundary
