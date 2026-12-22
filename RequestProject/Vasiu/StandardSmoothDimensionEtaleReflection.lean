import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A nontrivial étale source chart reflects the relative dimension of a
standard-smooth target chart. Both cotangent ranks are derived from the actual
standard-smooth presentations; no free/rank certificate is assumed. This is
an algebraic chart lemma, not yet geometric smoothness or dimension descent. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable (R B A : Type) [CommRing R] [CommRing B] [CommRing A]
variable [Nontrivial B] [Nontrivial A]
variable [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]

theorem standardSmooth_relativeDimension_of_formallyEtale (d : ℕ)
    [Algebra.IsStandardSmooth R B] [Algebra.FormallyEtale B A]
    [Algebra.IsStandardSmoothOfRelativeDimension d R A] :
    Algebra.IsStandardSmoothOfRelativeDimension d R B := by
  apply (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth (R := R) (S := B) d).mpr
  have h := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B A).rank_eq
  rw [Module.rank_baseChange, Cardinal.lift_id,
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := A) d] at h
  exact h

#print axioms standardSmooth_relativeDimension_of_formallyEtale
end VasiuICM
