import RequestProject.Vasiu.OrderedLaurentHomogeneousRealization

/-! Actual finite ordered Laurent cocycles below top degree have actual
finite-support homogeneous preimages. Alternating realization is PRODUCED. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] {N m : ℕ}

theorem exists_orderedLaurent_homogeneous_cocycle_boundary (hm : m+1 < N)
    (s : ∀ S : OrderedLaurentIndex N (m+1), PartialLaurentRing N (orderedLaurentCoordinateSet S) R)
    (n : ℤ) (hs : ∀ S, s S ∈ partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n)
    (hz : ∀ S, orderedLaurentDifferential R s S = 0) :
    ∃ b : ∀ S : OrderedLaurentIndex N m, PartialLaurentRing N (orderedLaurentCoordinateSet S) R,
      (∀ S, orderedLaurentDifferential R b S = s S) ∧
      (∀ S, b S ∈ partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n) := by
  classical
  obtain ⟨t,ht,hweight,hcoeff⟩ := exists_orderedLaurent_homogeneous_realization R s n hs
  have htz : ∀ v, partialLaurentTupleDifferential R t v = 0 := by
    intro v
    apply partialLaurent_coefficients_ext
    intro e
    let c := orderedLaurentAlternatingExtension R N (m+1)
      (fun S => partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e (s S))
    have hc : (fun w => partialLaurentCoefficient R (tupleCoordinateSet w) e (t w)) =
        alternatingTupleEval c := funext (hcoeff e)
    have hdc : alternatingCechDifferential c = 0 := by
      rw [← orderedLaurentAlternatingExtension_differential]
      have hzero : (fun S : OrderedLaurentIndex N (m+2) =>
          partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e
            (orderedLaurentDifferential R s S)) = 0 := by
        funext S
        simp [hz,partialLaurentCoefficient]
      rw [hzero]
      simp [orderedLaurentAlternatingExtension]
    rw [partialLaurentTupleDifferential_coefficient,hc,← alternatingTupleEval_differential,hdc]
    simp [alternatingTupleEval,partialLaurentCoefficient]
  obtain ⟨b,hb,hbw⟩ := exists_partialLaurent_homogeneous_cocycle_boundary R hm t n hweight htz
  refine ⟨fun S => b (orderedLaurentTuple N m S),?_,fun S => hbw _⟩
  intro S
  rw [orderedLaurentDifferential_of_tuple_sections,hb,ht]

end VasiuICM
#print axioms VasiuICM.exists_orderedLaurent_homogeneous_cocycle_boundary
