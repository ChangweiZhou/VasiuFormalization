import RequestProject.Vasiu.PartialLaurentHomogeneousBoundary

/-! The actual finite-support tuple insertion is R-linear. Its uniquely
specified Laurent coefficients retain the SAME integer weight. No infinite
support, completed homology or cohomology comparison is asserted. -/
noncomputable section
universe u
namespace VasiuICM
variable {N : ℕ} (R : Type u) [CommRing R]

abbrev PartialLaurentTupleTerm (m : ℕ) :=
  ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R

def partialLaurentTupleInsertion {m : ℕ} (s : PartialLaurentTupleTerm (N := N) R (m+1)) :
    PartialLaurentTupleTerm (N := N) R m :=
  Classical.choose (exists_partialLaurent_finiteSupport_insertion R s)

@[simp] theorem partialLaurentTupleInsertion_coefficient {m : ℕ}
    (s : PartialLaurentTupleTerm (N := N) R (m+1)) (e : Fin N → ℤ) (v : Fin m → Fin N) :
    partialLaurentCoefficient R (tupleCoordinateSet v) e (partialLaurentTupleInsertion R s v) =
      partialLaurentInsertionCoefficient R s e v :=
  Classical.choose_spec (exists_partialLaurent_finiteSupport_insertion R s) e v

lemma partialLaurentInsertionCoefficient_add {m : ℕ}
    (s t : PartialLaurentTupleTerm (N := N) R (m+1)) (e : Fin N → ℤ) (v : Fin m → Fin N) :
    partialLaurentInsertionCoefficient R (s+t) e v =
      partialLaurentInsertionCoefficient R s e v + partialLaurentInsertionCoefficient R t e v := by
  classical
  unfold partialLaurentInsertionCoefficient
  split_ifs with he
  · exact (partialLaurentCoefficientLinear R _ e).map_add _ _
  · exact (zero_add 0).symm

lemma partialLaurentInsertionCoefficient_smul {m : ℕ}
    (r : R) (s : PartialLaurentTupleTerm (N := N) R (m+1)) (e : Fin N → ℤ) (v : Fin m → Fin N) :
    partialLaurentInsertionCoefficient R (r • s) e v =
      r • partialLaurentInsertionCoefficient R s e v := by
  classical
  unfold partialLaurentInsertionCoefficient
  split_ifs with he
  · exact (partialLaurentCoefficientLinear R _ e).map_smul r _
  · exact (smul_zero r).symm

def partialLaurentTupleInsertionLinear (m : ℕ) :
    PartialLaurentTupleTerm (N := N) R (m+1) →ₗ[R] PartialLaurentTupleTerm (N := N) R m where
  toFun := partialLaurentTupleInsertion R
  map_add' s t := by
    funext v
    apply partialLaurent_coefficients_ext
    intro e
    rw [partialLaurentTupleInsertion_coefficient]
    change partialLaurentInsertionCoefficient R (s+t) e v =
      (partialLaurentCoefficientLinear R _ e)
        (partialLaurentTupleInsertion R s v + partialLaurentTupleInsertion R t v)
    rw [map_add]
    simp only [partialLaurentCoefficientLinear_apply, partialLaurentTupleInsertion_coefficient]
    exact partialLaurentInsertionCoefficient_add R s t e v
  map_smul' r s := by
    funext v
    apply partialLaurent_coefficients_ext
    intro e
    rw [partialLaurentTupleInsertion_coefficient]
    change partialLaurentInsertionCoefficient R (r • s) e v =
      (partialLaurentCoefficientLinear R _ e) (r • partialLaurentTupleInsertion R s v)
    rw [map_smul]
    simp only [partialLaurentCoefficientLinear_apply, partialLaurentTupleInsertion_coefficient]
    exact partialLaurentInsertionCoefficient_smul R r s e v

theorem partialLaurentTupleInsertion_weight {m : ℕ}
    (s : PartialLaurentTupleTerm (N := N) R (m+1)) (n : ℤ)
    (hs : ∀ v, s v ∈ partialLaurentWeightComponent N (tupleCoordinateSet v) R n) :
    ∀ v, partialLaurentTupleInsertion R s v ∈
      partialLaurentWeightComponent N (tupleCoordinateSet v) R n := by
  intro v e he
  have hne : partialLaurentCoefficient R (tupleCoordinateSet v) e.val
      (partialLaurentTupleInsertion R s v) ≠ 0 := by
    rw [partialLaurentCoefficient_admissible]
    exact Finsupp.mem_support_iff.mp he
  rw [partialLaurentTupleInsertion_coefficient] at hne
  exact partialLaurentInsertionCoefficient_weight_of_ne_zero R s n hs e.val v hne

end VasiuICM
#print axioms VasiuICM.partialLaurentTupleInsertionLinear
#print axioms VasiuICM.partialLaurentTupleInsertion_weight
