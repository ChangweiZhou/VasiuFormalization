import RequestProject.Vasiu.OrderedLaurentCompletedTopQuotient
import RequestProject.Vasiu.ProjectiveFormalFreeNativeTop
import RequestProject.Vasiu.CoefficientCompletionCochainFunctor

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 3000000

/-! Canonical comparison for the actual POSITIVE top homology of a single
ordered fixed-weight Laurent complex (N=q+2). This excludes N=1/H0 and does
not assert a formal-functions theorem for arbitrary coherent coefficients. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (q : ℕ) (n : ℤ) (I : Ideal R)

def orderedLaurentCompletedPositiveTopHomologyQuotientEquiv :
    (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R (q+2) n)).homology (q+1)
      ≃ₗ[AdicCompletion I R]
    (AdicCompletion I (OrderedLaurentWeightTerm R (q+2) (q+2) n) ⧸
      LinearMap.range (AdicCompletion.map I (orderedLaurentWeightDifferential R (q+2) (q+1) n))) := by
  let K := coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R (q+2) n)
  let S := K.sc' q (q+1) (q+2)
  let e := K.homologyIsoSc' q (q+1) (q+2)
    (CochainComplex.prev_nat_succ q) (CochainComplex.next ℕ (q+1))
  have hf : S.f.hom = AdicCompletion.map I (orderedLaurentWeightDifferential R (q+2) (q+1) n) := by
    change ((coefficientCompletionFunctor R I).map
      ((orderedLaurentWeightCochainComplex R (q+2) n).d q (q+1))).hom = _
    rw [orderedLaurentWeightCochainComplex_d]
    rfl
  have hg : S.g.hom = AdicCompletion.map I (orderedLaurentWeightDifferential R (q+2) (q+2) n) := by
    change ((coefficientCompletionFunctor R I).map
      ((orderedLaurentWeightCochainComplex R (q+2) n).d (q+1) ((q+1)+1))).hom = _
    rw [orderedLaurentWeightCochainComplex_d]
    rfl
  have hgzero : S.g = 0 := by
    apply ModuleCat.hom_ext
    rw [hg, orderedLaurentWeightDifferential_top_zero, AdicCompletion.map_zero]
    rfl
  let e' := (e ≪≫ S.asIsoHomologyι hgzero ≪≫ S.moduleCatOpcyclesIso).toLinearEquiv
  exact e'.trans (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range hf))

def orderedLaurentPositiveTopCompletionComparison :
    AdicCompletion I ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1))
      ≃ₗ[AdicCompletion I R]
    (coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R (q+2) n)).homology (q+1) :=
  (AdicCompletion.congr I (orderedLaurentPositiveTopHomologyQuotientEquiv R q n)).trans
    ((orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I).trans
      (orderedLaurentCompletedTopQuotientEquiv R (q+1) n I)).symm

/-- Literal completed quotient-projection readback of this comparison. -/
theorem orderedLaurentPositiveTopCompletionComparison_quotient_readback
    (x : AdicCompletion I (OrderedLaurentWeightTerm R (q+2) (q+2) n)) :
    orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I
      (orderedLaurentPositiveTopCompletionComparison R q n I
        ((AdicCompletion.congr I (orderedLaurentPositiveTopHomologyQuotientEquiv R q n)).symm
          (AdicCompletion.map I (orderedLaurentTopBoundary R (q+1) n).mkQ x))) =
      Submodule.Quotient.mk x := by
  change (orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I)
    (((AdicCompletion.congr I (orderedLaurentPositiveTopHomologyQuotientEquiv R q n)).trans
      ((orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I).trans
        (orderedLaurentCompletedTopQuotientEquiv R (q+1) n I)).symm)
      ((AdicCompletion.congr I (orderedLaurentPositiveTopHomologyQuotientEquiv R q n)).symm
        ((orderedLaurentCompletedTopQuotientEquiv R (q+1) n I) (Submodule.Quotient.mk x)))) = _
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

end VasiuICM
#print axioms VasiuICM.orderedLaurentPositiveTopCompletionComparison
#print axioms VasiuICM.orderedLaurentPositiveTopCompletionComparison_quotient_readback
