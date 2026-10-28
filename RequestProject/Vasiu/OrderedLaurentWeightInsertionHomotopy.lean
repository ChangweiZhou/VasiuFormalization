import RequestProject.Vasiu.OrderedLaurentInsertionHomotopy
import RequestProject.Vasiu.OrderedLaurentWeightDifferentialLinear

/-! Fixed-weight R-linear contraction of the ORIGINAL ordered Laurent
terms in positive native degrees below the top. The tuple-length-zero
augmentation remains separate from native H0. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)

def orderedLaurentWeightInsertion (m : ℕ) (n : ℤ) :
    OrderedLaurentWeightTerm R N (m+1) n →ₗ[R] OrderedLaurentWeightTerm R N m n where
  toFun s S := ⟨orderedLaurentInsertionLinear R N m (fun T => (s T).val) S,
    orderedLaurentInsertion_weight R N m (fun T => (s T).val) n (fun T => (s T).property) S⟩
  map_add' s t := by
    funext S
    apply Subtype.ext
    exact congrFun ((orderedLaurentInsertionLinear R N m).map_add
      (fun T => (s T).val) (fun T => (t T).val)) S
  map_smul' r s := by
    funext S
    apply Subtype.ext
    exact congrFun ((orderedLaurentInsertionLinear R N m).map_smul r (fun T => (s T).val)) S

theorem orderedLaurentWeightInsertion_homotopy (m : ℕ) (hm : m+1 < N) (n : ℤ) :
    (orderedLaurentWeightInsertion R N (m+1) n).comp
        (orderedLaurentWeightDifferential R N (m+1) n) +
      (orderedLaurentWeightDifferential R N m n).comp
        (orderedLaurentWeightInsertion R N m n) = LinearMap.id := by
  apply LinearMap.ext
  intro s
  funext S
  apply Subtype.ext
  exact orderedLaurentInsertion_homotopy R N m hm (fun T => (s T).val) S

/-- In native positive degree q+1, both maps are internal to the unaugmented
ordered complex. No vanishing statement for H0 is hidden in this identity. -/
theorem orderedLaurentWeightInsertion_positive_homotopy (q : ℕ) (hq : q+2 < N) (n : ℤ) :
    (orderedLaurentWeightInsertion R N (q+2) n).comp
        (orderedLaurentWeightDifferential R N (q+2) n) +
      (orderedLaurentWeightDifferential R N (q+1) n).comp
        (orderedLaurentWeightInsertion R N (q+1) n) = LinearMap.id :=
  orderedLaurentWeightInsertion_homotopy R N (q+1) hq n

end VasiuICM
#print axioms VasiuICM.orderedLaurentWeightInsertion
#print axioms VasiuICM.orderedLaurentWeightInsertion_positive_homotopy
