import RequestProject.Vasiu.OrderedLaurentFaceDifferential
import RequestProject.Vasiu.PartialLaurentTupleCocycleBoundary
import RequestProject.Vasiu.LaurentWeightAlternatingExactness

/-! The ACTUAL finite ordered Laurent restriction differential agrees with
native alternating forms, coefficient by coefficient, and squares to zero. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable (R : Type u) [CommRing R] {N m : ℕ}

theorem alternating_eq_of_ordered_values
    {c d : LaurentAlternatingCochain R N m}
    (h : ∀ S : OrderedLaurentIndex N m,
      alternatingTupleEval c (orderedLaurentTuple N m S) =
        alternatingTupleEval d (orderedLaurentTuple N m S)) : c = d := by
  calc
    c = orderedLaurentAlternatingExtension R N m
        (fun S => alternatingTupleEval c (orderedLaurentTuple N m S)) :=
      (orderedLaurentAlternatingExtension_unique R N m c).symm
    _ = orderedLaurentAlternatingExtension R N m
        (fun S => alternatingTupleEval d (orderedLaurentTuple N m S)) := by
      congr 1
      exact funext h
    _ = d := orderedLaurentAlternatingExtension_unique R N m d

theorem orderedLaurentDifferential_coefficient
    (s : ∀ S : OrderedLaurentIndex N m, PartialLaurentRing N (orderedLaurentCoordinateSet S) R)
    (e : Fin N → ℤ) (S : OrderedLaurentIndex N (m+1)) :
    partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e
      (orderedLaurentDifferential R s S) =
        ∑ j : Fin (m+1), (-1 : R)^j.val *
          partialLaurentCoefficient R (orderedLaurentCoordinateSet (orderedLaurentFace S j)) e
            (s (orderedLaurentFace S j)) := by
  change partialLaurentCoefficientLinear R (orderedLaurentCoordinateSet S) e
    (∑ j : Fin (m+1), (-1 : ℤ)^j.val •
      partialLaurentCoordinateRestriction R (orderedLaurentCoordinateSet_face_subset S j)
        (s (orderedLaurentFace S j))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hh := map_zsmul (partialLaurentCoefficientLinear R (orderedLaurentCoordinateSet S) e).toAddMonoidHom ((-1 : ℤ)^j.val)
    (partialLaurentCoordinateRestriction R (orderedLaurentCoordinateSet_face_subset S j)
      (s (orderedLaurentFace S j)))
  simpa only [LinearMap.toAddMonoidHom_coe,partialLaurentCoefficientLinear_apply,
    partialLaurentCoefficient_restriction,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using hh

theorem orderedLaurentAlternatingExtension_differential
    (s : ∀ S : OrderedLaurentIndex N m, PartialLaurentRing N (orderedLaurentCoordinateSet S) R)
    (e : Fin N → ℤ) :
    orderedLaurentAlternatingExtension R N (m+1)
      (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e
        (orderedLaurentDifferential R s S)) =
      alternatingCechDifferential (orderedLaurentAlternatingExtension R N m
        (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e (s S))) := by
  apply alternating_eq_of_ordered_values
  intro S
  rw [orderedLaurentAlternatingExtension_readback,alternatingTupleEval_differential,
    orderedLaurentDifferential_coefficient]
  unfold tupleCechDifferential
  apply Finset.sum_congr rfl
  intro j hj
  rw [← orderedLaurentTuple_face,orderedLaurentAlternatingExtension_readback]

theorem orderedLaurentDifferential_sq
    (s : ∀ S : OrderedLaurentIndex N m, PartialLaurentRing N (orderedLaurentCoordinateSet S) R)
    (S : OrderedLaurentIndex N (m+2)) :
    orderedLaurentDifferential R (orderedLaurentDifferential R s) S = 0 := by
  apply partialLaurent_coefficients_ext
  intro e
  have hh : orderedLaurentAlternatingExtension R N (m+2)
      (fun T => partialLaurentCoefficient R (orderedLaurentCoordinateSet T) e
        (orderedLaurentDifferential R (orderedLaurentDifferential R s) T)) = 0 := by
    rw [orderedLaurentAlternatingExtension_differential,
      orderedLaurentAlternatingExtension_differential,alternatingCechDifferential_sq]
  have hv := congrArg (fun c : LaurentAlternatingCochain R N (m+2) =>
    alternatingTupleEval c (orderedLaurentTuple N (m+2) S)) hh
  try dsimp only at hv
  rw [orderedLaurentAlternatingExtension_readback] at hv
  simpa [alternatingTupleEval,partialLaurentCoefficient] using! hv

end VasiuICM
#print axioms VasiuICM.orderedLaurentDifferential_coefficient
#print axioms VasiuICM.orderedLaurentAlternatingExtension_differential
#print axioms VasiuICM.orderedLaurentDifferential_sq
