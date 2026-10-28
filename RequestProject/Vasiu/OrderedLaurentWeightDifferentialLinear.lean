import RequestProject.Vasiu.OrderedLaurentHomogeneousRealization
import RequestProject.Vasiu.PartialLaurentFiniteAugmentationWeights

/-! Literal fixed-weight ordered Laurent terms and their R-linear signed
restriction differential. No abstract replacement complex is introduced. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable (R : Type u) [CommRing R] {N m : ℕ}

theorem partialLaurentCoordinateRestriction_weight {J K : Finset (Fin N)} (hJK : J ⊆ K)
    (n : ℤ) (p : PartialLaurentRing N J R)
    (hp : p ∈ partialLaurentWeightComponent N J R n) :
    partialLaurentCoordinateRestriction R hJK p ∈ partialLaurentWeightComponent N K R n := by
  intro e he
  have hne : partialLaurentCoefficient R K e.val
      (partialLaurentCoordinateRestriction R hJK p) ≠ 0 := by
    rw [partialLaurentCoefficient_admissible]
    exact Finsupp.mem_support_iff.mp he
  rw [partialLaurentCoefficient_restriction] at hne
  exact partialLaurentCoefficient_weight_of_ne_zero R J n p hp e.val hne

theorem orderedLaurentDifferential_weight
    (s : ∀ S : OrderedLaurentIndex N m, PartialLaurentRing N (orderedLaurentCoordinateSet S) R)
    (n : ℤ) (hs : ∀ S, s S ∈ partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n)
    (S : OrderedLaurentIndex N (m+1)) :
    orderedLaurentDifferential R s S ∈ partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n := by
  apply Submodule.sum_mem
  intro j hj
  exact (partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n).toAddSubgroup.zsmul_mem
    (partialLaurentCoordinateRestriction_weight R _ n _ (hs _)) _

abbrev OrderedLaurentWeightTerm (N m : ℕ) (n : ℤ) :=
  ∀ S : OrderedLaurentIndex N m, partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n

def orderedLaurentWeightDifferential (N m : ℕ) (n : ℤ) :
    OrderedLaurentWeightTerm R N m n →ₗ[R] OrderedLaurentWeightTerm R N (m+1) n where
  toFun s S := ⟨orderedLaurentDifferential R (fun T => (s T).val) S,
    orderedLaurentDifferential_weight R _ n (fun T => (s T).property) S⟩
  map_add' s t := by
    funext S
    apply Subtype.ext
    simp [orderedLaurentDifferential,Finset.sum_add_distrib,smul_add]
  map_smul' a s := by
    funext S
    apply Subtype.ext
    simp [orderedLaurentDifferential,Finset.smul_sum,smul_comm]

theorem orderedLaurentWeightDifferential_sq (N m : ℕ) (n : ℤ)
    (s : OrderedLaurentWeightTerm R N m n) :
    orderedLaurentWeightDifferential R N (m+1) n
      (orderedLaurentWeightDifferential R N m n s) = 0 := by
  funext S
  apply Subtype.ext
  exact orderedLaurentDifferential_sq R (fun T => (s T).val) S

theorem orderedLaurentWeightTerm_zero_finite (N : ℕ) (n : ℤ) :
    Module.Finite R (OrderedLaurentWeightTerm R N 0 n) := by
  letI (S : OrderedLaurentIndex N 0) :
      Module.Finite R (partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n) := by
    have hJ : orderedLaurentCoordinateSet S = ∅ := by
      simp [orderedLaurentCoordinateSet,tupleCoordinateSet]
    rw [hJ]
    exact partialLaurent_empty_weight_finite R N n
  infer_instance

theorem orderedLaurentWeightTerm_oneVariable_finite (n : ℤ) :
    Module.Finite R (OrderedLaurentWeightTerm R 1 1 n) := by
  letI (S : OrderedLaurentIndex 1 1) :
      Module.Finite R (partialLaurentWeightComponent 1 (orderedLaurentCoordinateSet S) R n) :=
    partialLaurent_one_weight_finite R _ n
  infer_instance

end VasiuICM
#print axioms VasiuICM.orderedLaurentWeightDifferential
#print axioms VasiuICM.orderedLaurentWeightDifferential_sq
#print axioms VasiuICM.orderedLaurentWeightTerm_zero_finite
#print axioms VasiuICM.orderedLaurentWeightTerm_oneVariable_finite
