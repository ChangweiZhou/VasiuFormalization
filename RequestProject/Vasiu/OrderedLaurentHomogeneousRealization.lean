import RequestProject.Vasiu.OrderedLaurentFiniteSupportRealization
import RequestProject.Vasiu.PartialLaurentHomogeneousBoundary
import RequestProject.Vasiu.OrderedLaurentAlternatingDifferential

/-! The SAME finite-support ordered realization preserves integer degree,
and restricting literal tuple sections back to sorted tuples commutes with
actual signed Laurent restriction differentials. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] {N m : ℕ}

theorem orderedLaurentDifferential_of_tuple_sections
    (s : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R)
    (S : OrderedLaurentIndex N (m+1)) :
    orderedLaurentDifferential R (fun T => s (orderedLaurentTuple N m T)) S =
      partialLaurentTupleDifferential R s (orderedLaurentTuple N (m+1) S) := by
  apply partialLaurent_coefficients_ext
  intro e
  rw [orderedLaurentDifferential_coefficient,partialLaurentTupleDifferential_coefficient]
  unfold tupleCechDifferential
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun v : Fin m → Fin N => (-1 : R)^j.val *
    partialLaurentCoefficient R (tupleCoordinateSet v) e (s v))
      (orderedLaurentTuple_face S j)

theorem exists_orderedLaurent_homogeneous_realization
    (s : ∀ S : OrderedLaurentIndex N m, PartialLaurentRing N (orderedLaurentCoordinateSet S) R)
    (n : ℤ) (hs : ∀ S, s S ∈ partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n) :
    ∃ b : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R,
      (∀ S, b (orderedLaurentTuple N m S) = s S) ∧
      (∀ v, b v ∈ partialLaurentWeightComponent N (tupleCoordinateSet v) R n) ∧
      (∀ e v, partialLaurentCoefficient R (tupleCoordinateSet v) e (b v) =
        alternatingTupleEval (orderedLaurentAlternatingExtension R N m
          (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e (s S))) v) := by
  classical
  obtain ⟨b,hb,hcoeff⟩ := exists_orderedLaurent_finiteSupport_realization R N m s
  refine ⟨b,hb,?_,hcoeff⟩
  intro v e he
  have hne : partialLaurentCoefficient R (tupleCoordinateSet v) e.val (b v) ≠ 0 := by
    rw [partialLaurentCoefficient_admissible]
    exact Finsupp.mem_support_iff.mp he
  by_contra hn
  have ha : (fun S : OrderedLaurentIndex N m =>
      partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e.val (s S)) = 0 := by
    funext S
    by_contra hS
    exact hn (partialLaurentCoefficient_weight_of_ne_zero R _ n _ (hs S) e.val hS)
  rw [hcoeff,ha] at hne
  simp [orderedLaurentAlternatingExtension,alternatingTupleEval] at hne

end VasiuICM
#print axioms VasiuICM.orderedLaurentDifferential_of_tuple_sections
#print axioms VasiuICM.exists_orderedLaurent_homogeneous_realization
