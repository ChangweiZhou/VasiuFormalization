import RequestProject.Vasiu.OrderedLaurentLinearRealization
import RequestProject.Vasiu.PartialLaurentInsertionHomotopy

/-! Literal ordered finite-support insertion and its augmented tuple-length
homotopy below top length. Native cochain degree zero is NOT asserted exact:
the m=0 formula uses the polynomial augmentation term of tuple length zero. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)

theorem orderedLaurentTupleRealization_differential (m : ℕ)
    (s : OrderedLaurentSectionTerm R N m) :
    orderedLaurentTupleRealization R N (m+1) (orderedLaurentDifferential R s) =
      partialLaurentTupleDifferential R (orderedLaurentTupleRealization R N m s) := by
  funext v
  apply partialLaurent_coefficients_ext
  intro e
  rw [orderedLaurentTupleRealization_coefficient,
    orderedLaurentAlternatingExtension_differential,
    alternatingTupleEval_differential, partialLaurentTupleDifferential_coefficient]
  congr 1
  funext w
  exact (orderedLaurentTupleRealization_coefficient R N m s e w).symm

def orderedLaurentInsertionLinear (m : ℕ) :
    OrderedLaurentSectionTerm R N (m+1) →ₗ[R] OrderedLaurentSectionTerm R N m where
  toFun s S := partialLaurentTupleInsertionLinear R m
    (orderedLaurentTupleRealizationLinear R N (m+1) s) (orderedLaurentTuple N m S)
  map_add' s t := by
    funext S
    simp only [map_add, Pi.add_apply]
  map_smul' r s := by
    funext S
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

theorem orderedLaurentInsertion_weight (m : ℕ)
    (s : OrderedLaurentSectionTerm R N (m+1)) (n : ℤ)
    (hs : ∀ S, s S ∈ partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n) :
    ∀ S, orderedLaurentInsertionLinear R N m s S ∈
      partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n :=
  fun S => partialLaurentTupleInsertion_weight R
    (orderedLaurentTupleRealization R N (m+1) s) n
    (orderedLaurentTupleRealization_weight R N (m+1) s n hs) (orderedLaurentTuple N m S)

theorem orderedLaurentInsertion_homotopy (m : ℕ) (hm : m+1 < N)
    (s : OrderedLaurentSectionTerm R N (m+1)) (S : OrderedLaurentIndex N (m+1)) :
    orderedLaurentInsertionLinear R N (m+1) (orderedLaurentDifferential R s) S +
      orderedLaurentDifferential R (orderedLaurentInsertionLinear R N m s) S = s S := by
  change partialLaurentTupleInsertion R
      (orderedLaurentTupleRealization R N (m+2) (orderedLaurentDifferential R s))
      (orderedLaurentTuple N (m+1) S) +
    orderedLaurentDifferential R
      (fun T => partialLaurentTupleInsertion R (orderedLaurentTupleRealization R N (m+1) s)
        (orderedLaurentTuple N m T)) S = s S
  rw [orderedLaurentTupleRealization_differential,
    orderedLaurentDifferential_of_tuple_sections,
    partialLaurentTupleInsertion_homotopy R hm,
    orderedLaurentTupleRealization_readback]

end VasiuICM
#print axioms VasiuICM.orderedLaurentTupleRealization_differential
#print axioms VasiuICM.orderedLaurentInsertionLinear
#print axioms VasiuICM.orderedLaurentInsertion_homotopy
