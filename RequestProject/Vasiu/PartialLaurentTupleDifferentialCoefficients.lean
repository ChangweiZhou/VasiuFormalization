import RequestProject.Vasiu.PartialLaurentTupleCoefficientSupport

/-! The alternating restriction differential on the literal partial Laurent
rings reads back coefficientwise to the checked Laurent tuple differential. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable {N : ℕ} (R : Type u) [CommRing R]

def partialLaurentCoefficientLinear (J : Finset (Fin N)) (e : Fin N → ℤ) :
    PartialLaurentRing N J R →ₗ[R] R :=
  (Finsupp.lapply e).comp
    ((AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp (partialLaurentFullMap R J).toLinearMap)

@[simp] theorem partialLaurentCoefficientLinear_apply (J : Finset (Fin N))
    (e : Fin N → ℤ) (p : PartialLaurentRing N J R) :
    partialLaurentCoefficientLinear R J e p = partialLaurentCoefficient R J e p := rfl

theorem tupleCoordinateSet_removeNth_subset {m : ℕ}
    (v : Fin (m + 1) → Fin N) (j : Fin (m + 1)) :
    tupleCoordinateSet (j.removeNth v) ⊆ tupleCoordinateSet v := by
  intro i hi
  obtain ⟨a,ha⟩ := (mem_tupleCoordinateSet _ _).mp hi
  exact (mem_tupleCoordinateSet _ _).mpr ⟨j.succAbove a,ha⟩

def partialLaurentTupleDifferential {m : ℕ}
    (s : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (v : Fin (m + 1) → Fin N) : PartialLaurentRing N (tupleCoordinateSet v) R :=
  ∑ j : Fin (m + 1), (-1 : R) ^ j.val •
    partialLaurentCoordinateRestriction R (tupleCoordinateSet_removeNth_subset v j)
      (s (j.removeNth v))

theorem partialLaurentTupleDifferential_coefficient {m : ℕ}
    (s : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (e : Fin N → ℤ) (v : Fin (m + 1) → Fin N) :
    partialLaurentCoefficient R (tupleCoordinateSet v) e (partialLaurentTupleDifferential R s v) =
      tupleCechDifferential
        (fun w => partialLaurentCoefficient R (tupleCoordinateSet w) e (s w)) v := by
  change partialLaurentCoefficientLinear R (tupleCoordinateSet v) e
    (∑ j : Fin (m + 1), (-1 : R) ^ j.val •
      partialLaurentCoordinateRestriction R (tupleCoordinateSet_removeNth_subset v j)
        (s (j.removeNth v))) = _
  rw [map_sum]
  simp only [map_smul, partialLaurentCoefficientLinear_apply,
    partialLaurentCoefficient_restriction, smul_eq_mul, tupleCechDifferential]

end VasiuICM
#print axioms VasiuICM.tupleCoordinateSet_removeNth_subset
#print axioms VasiuICM.partialLaurentTupleDifferential_coefficient
