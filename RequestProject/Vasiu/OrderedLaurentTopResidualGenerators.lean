import RequestProject.Vasiu.OrderedLaurentHomogeneousRealization
import RequestProject.Vasiu.PartialLaurentTopResidualGenerators

/-! Finite exceptional generators for actual ORDERED top Laurent cochains.
The previously explicit alternating-coefficient premise is now produced from
ordered sections, with finite support and exact sorted readback. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] {m : ℕ}

theorem orderedLaurent_top_residual_generators
    (s : ∀ S : OrderedLaurentIndex (m+1) (m+1),
      PartialLaurentRing (m+1) (orderedLaurentCoordinateSet S) R)
    (n : ℤ)
    (hs : ∀ S, s S ∈ partialLaurentWeightComponent (m+1) (orderedLaurentCoordinateSet S) R n) :
    ∃ b : ∀ S : OrderedLaurentIndex (m+1) m,
        PartialLaurentRing (m+1) (orderedLaurentCoordinateSet S) R,
      (∀ S, b S ∈ partialLaurentWeightComponent (m+1) (orderedLaurentCoordinateSet S) R n) ∧
      ∃ a : negativeLaurentWeightModule R (m+1) n,
        ∀ e S, partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e (s S) =
          partialLaurentCoefficient R (orderedLaurentCoordinateSet S) e
            (orderedLaurentDifferential R b S) +
          a.val e * alternatingTupleEval (Pi.basisFun R (Fin (m+1))).det
            (orderedLaurentTuple (m+1) (m+1) S) := by
  obtain ⟨t,ht,hweight,hcoeff⟩ := exists_orderedLaurent_homogeneous_realization R s n hs
  have hAlt : ∀ e : Fin (m+1) → ℤ,
      ∃ c : LaurentAlternatingCochain R (m+1) (m+1),
        alternatingTupleEval c = fun v => partialLaurentCoefficient R (tupleCoordinateSet v) e (t v) := by
    intro e
    exact ⟨_,(funext (hcoeff e)).symm⟩
  obtain ⟨b,hb,a,ha⟩ := partialLaurent_top_residual_generators R t n hweight hAlt
  refine ⟨fun S => b (orderedLaurentTuple (m+1) m S),fun S => hb _,a,?_⟩
  intro e S
  rw [orderedLaurentDifferential_of_tuple_sections]
  have h := ha e (orderedLaurentTuple (m+1) (m+1) S)
  rw [ht] at h
  exact h

end VasiuICM
#print axioms VasiuICM.orderedLaurent_top_residual_generators
