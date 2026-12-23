import RequestProject.Vasiu.PartialLaurentHomogeneousBoundary
import RequestProject.Vasiu.FiniteNegativeLaurentWeights
import RequestProject.Vasiu.LaurentTopAlternatingCoefficient

/-! Finite exceptional generators for ACTUAL top Laurent tuple sections.
The alternating realization of coefficient families is explicit input: it is
not asserted for arbitrary tuple sections. The residual scalar family is the
all-negative filter of the actual identity-tuple section, hence finite. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] {m : ℕ}

theorem partialLaurent_top_residual_generators
    (s : ∀ v : Fin (m + 1) → Fin (m + 1),
      PartialLaurentRing (m + 1) (tupleCoordinateSet v) R)
    (n : ℤ)
    (hs : ∀ v, s v ∈ partialLaurentWeightComponent (m + 1) (tupleCoordinateSet v) R n)
    (hAlt : ∀ e : Fin (m + 1) → ℤ,
      ∃ c : LaurentAlternatingCochain R (m + 1) (m + 1),
        alternatingTupleEval c =
          fun v => partialLaurentCoefficient R (tupleCoordinateSet v) e (s v)) :
    ∃ b : ∀ v : Fin m → Fin (m + 1),
        PartialLaurentRing (m + 1) (tupleCoordinateSet v) R,
      (∀ w, b w ∈ partialLaurentWeightComponent (m + 1) (tupleCoordinateSet w) R n) ∧
      ∃ a : negativeLaurentWeightModule R (m + 1) n,
        ∀ e v, partialLaurentCoefficient R (tupleCoordinateSet v) e (s v) =
          partialLaurentCoefficient R (tupleCoordinateSet v) e
            (partialLaurentTupleDifferential R b v) +
          a.val e * alternatingTupleEval (Pi.basisFun R (Fin (m + 1))).det v := by
  classical
  obtain ⟨b,hb⟩ := exists_partialLaurent_finiteSupport_insertion R s
  have hbw : ∀ w, b w ∈ partialLaurentWeightComponent (m + 1) (tupleCoordinateSet w) R n := by
    intro w e he
    have hne : partialLaurentCoefficient R (tupleCoordinateSet w) e.val (b w) ≠ 0 := by
      rw [partialLaurentCoefficient_admissible]
      exact Finsupp.mem_support_iff.mp he
    rw [hb] at hne
    exact partialLaurentInsertionCoefficient_weight_of_ne_zero R s n hs e.val w hne
  let a : (Fin (m + 1) → ℤ) →₀ R :=
    -- Mathlib v4.34: Laurent rings are a structure; filter their coefficients.
    (partialLaurentFullMap R (tupleCoordinateSet id) (s id)).coeff.filter (fun e => ∀ i, e i < 0)
  have ha : a ∈ negativeLaurentWeightModule R (m + 1) n := by
    intro e he
    have hne : a e ≠ 0 := Finsupp.mem_support_iff.mp he
    have hneg : ∀ i, e i < 0 := by
      by_contra hh
      simp [a,Finsupp.filter_apply,hh] at hne
    have hcoef : partialLaurentCoefficient R (tupleCoordinateSet id) e (s id) ≠ 0 := by
      simpa [a,Finsupp.filter_apply,hneg,partialLaurentCoefficient] using! hne
    exact ⟨hneg,partialLaurentCoefficient_weight_of_ne_zero R _ n _ (hs id) e hcoef⟩
  refine ⟨b,hbw,⟨a,ha⟩,?_⟩
  intro e v
  obtain ⟨c,hc⟩ := hAlt e
  by_cases he : ∃ k, 0 ≤ e k
  · have hneg : ¬ ∀ i, e i < 0 := by
      intro hh
      obtain ⟨k,hk⟩ := he
      exact (not_lt_of_ge hk) (hh k)
    have hae : a e = 0 := by simp [a,Finsupp.filter_apply,hneg]
    have hbe : (fun w => partialLaurentCoefficient R (tupleCoordinateSet w) e (b w)) =
        tupleCechInsert (Classical.choose he) (alternatingTupleEval c) := by
      funext w
      rw [hb]
      simp only [partialLaurentInsertionCoefficient,dif_pos he,tupleCechInsert]
      exact (congrFun hc _).symm
    have hdelta : partialLaurentCoefficient R (tupleCoordinateSet v) e
        (partialLaurentTupleDifferential R b v) =
        partialLaurentCoefficient R (tupleCoordinateSet v) e (s v) := by
      rw [partialLaurentTupleDifferential_coefficient,hbe,
        ← alternatingTupleEval_insert, ← alternatingTupleEval_differential,
        alternatingCech_top_boundary]
      exact congrFun hc v
    simp only [hae,zero_mul,add_zero,hdelta]
  · have hneg : ∀ i, e i < 0 := fun i => lt_of_not_ge (fun hi => he ⟨i,hi⟩)
    have hae : a e = partialLaurentCoefficient R (tupleCoordinateSet id) e (s id) := by
      simp [a,Finsupp.filter_apply,hneg,partialLaurentCoefficient]
    have hbe : (fun w => partialLaurentCoefficient R (tupleCoordinateSet w) e (b w)) = 0 := by
      funext w
      rw [hb]
      simp [partialLaurentInsertionCoefficient,he]
    have hdelta : partialLaurentCoefficient R (tupleCoordinateSet v) e
        (partialLaurentTupleDifferential R b v) = 0 := by
      rw [partialLaurentTupleDifferential_coefficient,hbe]
      simp [tupleCechDifferential]
    rw [hdelta,zero_add,hae]
    have hd := alternating_top_tuple_det c v
    rw [congrFun hc v,congrFun hc id] at hd
    exact hd

end VasiuICM
#print axioms VasiuICM.partialLaurent_top_residual_generators
