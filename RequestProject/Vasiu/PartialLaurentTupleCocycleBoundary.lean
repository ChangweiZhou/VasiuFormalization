import RequestProject.Vasiu.PartialLaurentFiniteSupportContraction
import RequestProject.Vasiu.PartialLaurentTupleDifferentialCoefficients

/-! Actual finite-support Laurent boundaries below the top tuple length.
The length-zero term is the empty-inversion polynomial term, not silently
identified with the coefficient ring or a fixed homogeneous degree. -/
noncomputable section
universe u
namespace VasiuICM
variable {N : ℕ} (R : Type u) [CommRing R]

theorem partialLaurent_coefficients_ext (J : Finset (Fin N))
    {p q : PartialLaurentRing N J R}
    (h : ∀ e, partialLaurentCoefficient R J e p = partialLaurentCoefficient R J e q) : p = q := by
  have hi : Function.Injective (partialLaurentFullMap R J) :=
    AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  -- Mathlib v4.34: Laurent rings are a structure; compare through their coefficients.
  exact hi (AddMonoidAlgebra.ext (Finsupp.ext h))

theorem partialLaurentCoefficient_allNegative_zero {m : ℕ} (hm : m < N)
    (v : Fin m → Fin N) (p : PartialLaurentRing N (tupleCoordinateSet v) R)
    (e : Fin N → ℤ) (he : ¬ ∃ k, 0 ≤ e k) :
    partialLaurentCoefficient R (tupleCoordinateSet v) e p = 0 := by
  apply partialLaurentCoefficient_zero_of_not_mem
  intro ha
  have hv : Function.Surjective v := by
    intro i
    exact (partialLaurentExponent_tuple_iff v e).mp ha i
      (lt_of_not_ge (fun h => he ⟨i,h⟩))
  have hcard := Fintype.card_le_of_surjective v hv
  have : N ≤ m := by simpa using! hcard
  exact (Nat.not_le_of_lt hm) this

theorem exists_partialLaurent_tuple_cocycle_boundary {m : ℕ} (hm : m + 1 < N)
    (s : ∀ v : Fin (m + 1) → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (hz : ∀ v, partialLaurentTupleDifferential R s v = 0) :
    ∃ b : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R,
      (∀ v, partialLaurentTupleDifferential R b v = s v) ∧
      (∀ e v, partialLaurentCoefficient R (tupleCoordinateSet v) e (b v) =
        partialLaurentInsertionCoefficient R s e v) := by
  classical
  obtain ⟨b,hb⟩ := exists_partialLaurent_finiteSupport_insertion R s
  refine ⟨b,?_,hb⟩
  intro v
  apply partialLaurent_coefficients_ext
  intro e
  let c := fun w => partialLaurentCoefficient R (tupleCoordinateSet w) e (s w)
  have hdc : tupleCechDifferential c = 0 := by
    funext w
    rw [← partialLaurentTupleDifferential_coefficient R s e w, hz]
    simp [partialLaurentCoefficient]
  by_cases he : ∃ k, 0 ≤ e k
  · have hbe : (fun w => partialLaurentCoefficient R (tupleCoordinateSet w) e (b w)) =
        tupleCechInsert (Classical.choose he) c := by
      funext w
      rw [hb]
      simp [partialLaurentInsertionCoefficient,he,tupleCechInsert,c]
    rw [partialLaurentTupleDifferential_coefficient,hbe]
    have hh := tupleCech_insert_differential (Classical.choose he) c v
    rw [hdc] at hh
    simpa [tupleCechInsert,c] using! hh
  · have hbe : (fun w => partialLaurentCoefficient R (tupleCoordinateSet w) e (b w)) = 0 := by
      funext w
      rw [hb]
      simp [partialLaurentInsertionCoefficient,he]
    rw [partialLaurentTupleDifferential_coefficient,hbe,
      partialLaurentCoefficient_allNegative_zero R hm v (s v) e he]
    simp [tupleCechDifferential]

end VasiuICM
#print axioms VasiuICM.partialLaurent_coefficients_ext
#print axioms VasiuICM.partialLaurentCoefficient_allNegative_zero
#print axioms VasiuICM.exists_partialLaurent_tuple_cocycle_boundary
