import RequestProject.Vasiu.OrderedLaurentWeightInsertionHomotopy
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! Completion transports the proved LINEAR contraction of the original
ordered fixed-weight middle terms. This concerns positive native degrees
below top, not H0, the top residual, or a general formal-functions theorem. -/
noncomputable section
universe u
namespace VasiuICM

lemma adicCompletion_map_add_linear
    {R M V : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (I : Ideal R) (f g : M →ₗ[R] V) :
    AdicCompletion.map I (f+g) = AdicCompletion.map I f + AdicCompletion.map I g := by
  apply LinearMap.ext
  intro x
  apply AdicCompletion.ext
  intro a
  change (f+g).reduceModIdeal (I^a) (x.val a) =
    f.reduceModIdeal (I^a) (x.val a) + g.reduceModIdeal (I^a) (x.val a)
  generalize x.val a = y
  refine Submodule.Quotient.induction_on _ y ?_
  intro z
  rfl

variable (R : Type u) [CommRing R] (N : ℕ) (I : Ideal R)

theorem orderedLaurentWeightInsertion_completed_positive_homotopy
    (q : ℕ) (hq : q+2 < N) (n : ℤ) :
    (AdicCompletion.map I (orderedLaurentWeightInsertion R N (q+2) n)).comp
        (AdicCompletion.map I (orderedLaurentWeightDifferential R N (q+2) n)) +
      (AdicCompletion.map I (orderedLaurentWeightDifferential R N (q+1) n)).comp
        (AdicCompletion.map I (orderedLaurentWeightInsertion R N (q+1) n)) = LinearMap.id := by
  rw [AdicCompletion.map_comp, AdicCompletion.map_comp, ← adicCompletion_map_add_linear,
    orderedLaurentWeightInsertion_positive_homotopy R N q hq n, AdicCompletion.map_id]

/-- An actual completed middle cocycle has the completed insertion as a
boundary witness. No compatible family of arbitrarily chosen lifts is used. -/
theorem orderedLaurentWeight_completed_positive_cocycle_boundary
    (q : ℕ) (hq : q+2 < N) (n : ℤ)
    (x : AdicCompletion I (OrderedLaurentWeightTerm R N (q+2) n))
    (hx : AdicCompletion.map I (orderedLaurentWeightDifferential R N (q+2) n) x = 0) :
    AdicCompletion.map I (orderedLaurentWeightDifferential R N (q+1) n)
      (AdicCompletion.map I (orderedLaurentWeightInsertion R N (q+1) n) x) = x := by
  have h := LinearMap.congr_fun
    (orderedLaurentWeightInsertion_completed_positive_homotopy R N I q hq n) x
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    hx, map_zero, zero_add] using h

end VasiuICM
#print axioms VasiuICM.adicCompletion_map_add_linear
#print axioms VasiuICM.orderedLaurentWeight_completed_positive_cocycle_boundary
