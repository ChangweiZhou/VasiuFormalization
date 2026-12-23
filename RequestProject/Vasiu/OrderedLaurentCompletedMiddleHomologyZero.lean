import RequestProject.Vasiu.OrderedLaurentCompletedMiddleContraction
import RequestProject.Vasiu.CoefficientCompletionCochainFunctor
import RequestProject.Vasiu.OrderedLaurentWeightHomologyFinite

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 3000000

/-! Native positive middle homology of the actual completed ordered Laurent
complex is zero, using its explicit completed insertion boundary witness. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (n : ℤ) (I : Ideal R)

theorem orderedLaurentCompletedMiddleHomology_isZero (q : ℕ) (hq : q+2 < N) :
    IsZero ((coefficientCompletedCochainComplex R I
      (orderedLaurentWeightCochainComplex R N n)).homology (q+1)) := by
  let K := coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R N n)
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [K.exactAt_iff' q (q+1) (q+2) (CochainComplex.prev_nat_succ q) (CochainComplex.next ℕ (q+1))]
  let S := K.sc' q (q+1) (q+2)
  change S.Exact
  have hf : S.f.hom = AdicCompletion.map I (orderedLaurentWeightDifferential R N (q+1) n) := by
    change ((coefficientCompletionFunctor R I).map
      ((orderedLaurentWeightCochainComplex R N n).d q (q+1))).hom = _
    rw [orderedLaurentWeightCochainComplex_d]
    rfl
  have hg : S.g.hom = AdicCompletion.map I (orderedLaurentWeightDifferential R N (q+2) n) := by
    change ((coefficientCompletionFunctor R I).map
      ((orderedLaurentWeightCochainComplex R N n).d (q+1) ((q+1)+1))).hom = _
    rw [orderedLaurentWeightCochainComplex_d]
    rfl
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr
  change Function.Exact S.f.hom S.g.hom
  intro x
  constructor
  · intro hx
    rw [hg] at hx
    refine ⟨AdicCompletion.map I (orderedLaurentWeightInsertion R N (q+1) n) x,?_⟩
    change S.f.hom _ = x
    rw [hf]
    exact orderedLaurentWeight_completed_positive_cocycle_boundary R N I q hq n x hx
  · rintro ⟨y,rfl⟩
    change (S.f ≫ S.g).hom y = 0
    rw [S.zero]
    rfl

end VasiuICM
#print axioms VasiuICM.orderedLaurentCompletedMiddleHomology_isZero
