import RequestProject.Vasiu.OriginalPrescribedLocalRepresentatives
import Mathlib.Algebra.Polynomial.Monic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finite tuples and monic polynomials descend to one actual contracted-prime
stage localization, with the original transition maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

theorem originalStageLocal_exists_tuple_above
    (i : ThreeDivisibleUnitDrinfeldLevel R) (n : ℕ)
    (x : Fin n → Localization.AtPrime P) :
    ∃ j, ∃ h : i ≤ j, ∃ a : Fin n → originalStageLocalRing R P j,
      ∀ k, originalStageLocalToFull R P j (a k) = x k := by
  induction n generalizing i with
  | zero =>
      exact ⟨i, le_rfl, Fin.elim0, fun k => Fin.elim0 k⟩
  | succ n ih =>
      obtain ⟨j, hij, a, ha⟩ := originalStageLocal_exists_representative_above R P i (x 0)
      obtain ⟨k, hjk, b, hb⟩ := ih j (fun t => x t.succ)
      refine ⟨k, hij.trans hjk,
        Fin.cases (originalStageLocalTransition R P hjk a) b, ?_⟩
      intro t
      refine Fin.cases ?_ (fun t => hb t) t
      change originalStageLocalToFull R P k
        (originalStageLocalTransition R P hjk a) = x 0
      have hc := congrArg (fun f => f a) (originalStageLocalToFull_comp_transition R P hjk)
      exact hc.trans ha

theorem originalStageLocal_exists_monicPolynomial_above
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (q : (Localization.AtPrime P)[X]) (hq : q.Monic) :
    ∃ j, ∃ h : i ≤ j, ∃ Q : (originalStageLocalRing R P j)[X],
      Q.Monic ∧ Q.map (originalStageLocalToFull R P j) = q := by
  obtain ⟨j, hij, a, ha⟩ := originalStageLocal_exists_tuple_above R P i q.natDegree
    (fun k => q.coeff k.val)
  refine ⟨j, hij, X ^ q.natDegree + ∑ k : Fin q.natDegree, C (a k) * X ^ k.val,
    monic_X_pow_add (degree_sum_fin_lt a), ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, ha]
  rw [Fin.sum_univ_eq_sum_range (fun k => C (q.coeff k) * X ^ k) q.natDegree]
  exact hq.as_sum.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageLocal_exists_tuple_above
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageLocal_exists_monicPolynomial_above
