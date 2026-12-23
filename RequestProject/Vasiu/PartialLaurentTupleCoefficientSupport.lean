import RequestProject.Vasiu.PartialLaurentCoordinateRestriction
import RequestProject.Vasiu.LaurentWeightCechTupleContraction

/-! Coefficients of the ACTUAL partial Laurent rings, with exact restriction
readback. On a tuple chart, admissible Laurent exponents are precisely those
whose negative coordinates occur in the tuple. -/
noncomputable section
universe u
namespace VasiuICM
variable {N : ℕ} (R : Type u) [CommRing R]

def partialLaurentFullMap (J : Finset (Fin N)) :
    PartialLaurentRing N J R →ₐ[R] AddMonoidAlgebra R (Fin N → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (partialLaurentExponent N J).subtype

def partialLaurentCoefficient (J : Finset (Fin N))
    (e : Fin N → ℤ) (p : PartialLaurentRing N J R) : R :=
  (partialLaurentFullMap R J p).coeff e

theorem partialLaurentCoefficient_admissible (J : Finset (Fin N))
    (e : partialLaurentExponent N J) (p : PartialLaurentRing N J R) :
    partialLaurentCoefficient R J e.val p = p.coeff e :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective p.coeff e

theorem partialLaurentCoefficient_zero_of_not_mem (J : Finset (Fin N))
    (e : Fin N → ℤ) (p : PartialLaurentRing N J R)
    (he : e ∉ partialLaurentExponent N J) :
    partialLaurentCoefficient R J e p = 0 := by
  show Finsupp.mapDomain _ p.coeff e = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a,ha⟩
  exact he (ha ▸ a.property)

theorem partialLaurentFullMap_restriction {J K : Finset (Fin N)} (hJK : J ⊆ K) :
    (partialLaurentFullMap R K).comp (partialLaurentCoordinateRestriction R hJK) =
      partialLaurentFullMap R J := by
  unfold partialLaurentFullMap partialLaurentCoordinateRestriction
  rw [← AddMonoidAlgebra.mapDomainAlgHom_comp]
  rfl

theorem partialLaurentCoefficient_restriction {J K : Finset (Fin N)} (hJK : J ⊆ K)
    (e : Fin N → ℤ) (p : PartialLaurentRing N J R) :
    partialLaurentCoefficient R K e (partialLaurentCoordinateRestriction R hJK p) =
      partialLaurentCoefficient R J e p := by
  exact congrArg (fun f : PartialLaurentRing N J R →ₐ[R]
    AddMonoidAlgebra R (Fin N → ℤ) => (f p).coeff e) (partialLaurentFullMap_restriction R hJK)

def tupleCoordinateSet {m : ℕ} (v : Fin m → Fin N) : Finset (Fin N) :=
  Finset.univ.image v

@[simp] theorem mem_tupleCoordinateSet {m : ℕ} (v : Fin m → Fin N) (i : Fin N) :
    i ∈ tupleCoordinateSet v ↔ i ∈ Set.range v := by
  simp [tupleCoordinateSet]

theorem partialLaurentExponent_tuple_iff {m : ℕ} (v : Fin m → Fin N)
    (e : Fin N → ℤ) :
    e ∈ partialLaurentExponent N (tupleCoordinateSet v) ↔ LaurentWeightAdmissible e v := by
  constructor
  · intro he i hi
    by_contra hni
    have hn : i ∉ tupleCoordinateSet v := by simpa using! hni
    exact (not_lt_of_ge (he i hn)) hi
  · intro he i hi
    by_contra hn
    have hneg : e i < 0 := lt_of_not_ge hn
    exact hi ((mem_tupleCoordinateSet v i).mpr (he i hneg))

theorem partialLaurent_tuple_coefficients_supported {m : ℕ}
    (s : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (e : Fin N → ℤ) :
    LaurentWeightSupported e (fun v => partialLaurentCoefficient R (tupleCoordinateSet v) e (s v)) := by
  intro v hv
  apply partialLaurentCoefficient_zero_of_not_mem
  exact fun he => hv ((partialLaurentExponent_tuple_iff v e).mp he)

end VasiuICM
#print axioms VasiuICM.partialLaurentCoefficient_admissible
#print axioms VasiuICM.partialLaurentCoefficient_restriction
#print axioms VasiuICM.partialLaurentExponent_tuple_iff
#print axioms VasiuICM.partialLaurent_tuple_coefficients_supported
