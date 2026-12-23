import RequestProject.Vasiu.PartialLaurentTupleCoefficientSupport

/-! Finite-support assembly of the per-weight insertion on actual partial
Laurent tuple sections. The support bound is PRODUCED from the finite tuple
family and its actual Laurent supports, not an assumption on a preimage. -/
noncomputable section
universe u
namespace VasiuICM
variable {N : ℕ} (R : Type u) [CommRing R]

def partialLaurentTupleSupport {m : ℕ}
    (s : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R) :
    Finset (Fin N → ℤ) :=
  Finset.univ.biUnion (fun v => (partialLaurentFullMap R (tupleCoordinateSet v) (s v)).coeff.support)

def partialLaurentInsertionCoefficient {m : ℕ}
    (s : ∀ v : Fin (m + 1) → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (e : Fin N → ℤ) (v : Fin m → Fin N) : R :=
  if he : ∃ k, 0 ≤ e k then
    partialLaurentCoefficient R (tupleCoordinateSet (Fin.cons (Classical.choose he) v)) e
      (s (Fin.cons (Classical.choose he) v))
  else 0

theorem partialLaurentInsertionCoefficient_support {m : ℕ}
    (s : ∀ v : Fin (m + 1) → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (e : Fin N → ℤ) (v : Fin m → Fin N)
    (hne : partialLaurentInsertionCoefficient R s e v ≠ 0) :
    e ∈ partialLaurentTupleSupport R s := by
  classical
  unfold partialLaurentInsertionCoefficient at hne
  split_ifs at hne with he
  · apply Finset.mem_biUnion.mpr
    refine ⟨Fin.cons (Classical.choose he) v,Finset.mem_univ _,?_⟩
    exact Finsupp.mem_support_iff.mpr hne
  · exact False.elim (hne rfl)

theorem partialLaurentInsertionCoefficient_supported {m : ℕ}
    (s : ∀ v : Fin (m + 1) → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (e : Fin N → ℤ) :
    LaurentWeightSupported e (partialLaurentInsertionCoefficient R s e) := by
  classical
  intro v hv
  by_cases he : ∃ k, 0 ≤ e k
  · have hs := (partialLaurent_tuple_coefficients_supported R s e).insert
      (Classical.choose he) (Classical.choose_spec he)
    simpa [partialLaurentInsertionCoefficient,he,tupleCechInsert] using! hs v hv
  · simp [partialLaurentInsertionCoefficient,he]

theorem exists_partialLaurent_finiteSupport_insertion {m : ℕ}
    (s : ∀ v : Fin (m + 1) → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R) :
    ∃ b : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R,
      ∀ e v, partialLaurentCoefficient R (tupleCoordinateSet v) e (b v) =
        partialLaurentInsertionCoefficient R s e v := by
  classical
  have hv (v : Fin m → Fin N) :
      ∃ b : PartialLaurentRing N (tupleCoordinateSet v) R,
        ∀ e, partialLaurentCoefficient R (tupleCoordinateSet v) e b =
          partialLaurentInsertionCoefficient R s e v := by
    let t : (Fin N → ℤ) →₀ R := Finsupp.onFinset (partialLaurentTupleSupport R s)
      (fun e => partialLaurentInsertionCoefficient R s e v)
      (fun e he => partialLaurentInsertionCoefficient_support R s e v he)
    have ht : t ∈ Set.range (Finsupp.mapDomain
        (Subtype.val : partialLaurentExponent N (tupleCoordinateSet v) → (Fin N → ℤ))) := by
      apply (Finsupp.mem_range_mapDomain_iff Subtype.val Subtype.val_injective t).mpr
      intro e he
      change partialLaurentInsertionCoefficient R s e v = 0
      apply partialLaurentInsertionCoefficient_supported R s e v
      intro ha
      apply he
      exact ⟨⟨e,(partialLaurentExponent_tuple_iff v e).mpr ha⟩,rfl⟩
    obtain ⟨b,hb⟩ := ht
    refine ⟨AddMonoidAlgebra.ofCoeff b,fun e => ?_⟩
    exact congrArg (fun z : (Fin N → ℤ) →₀ R => z e) hb
  choose b hb using hv
  exact ⟨b,fun e v => hb v e⟩

end VasiuICM
#print axioms VasiuICM.partialLaurentInsertionCoefficient_support
#print axioms VasiuICM.partialLaurentInsertionCoefficient_supported
#print axioms VasiuICM.exists_partialLaurent_finiteSupport_insertion
