import RequestProject.Vasiu.ProjectiveFormalFreeRestrictedHomology
import RequestProject.Vasiu.CoefficientCompletionCochainEvaluation
import RequestProject.Vasiu.OrderedLaurentCompletedNativeTop

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 3000000

/-! Native scalar-restriction bridge and actual completed-cochain
coordinate evaluation on homology. These maps are not defined by transport
through a chosen finite free module. Their comparison with completed
original homology is a further representative diagram. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

private instance completionRestrictScalars_preservesHomology :
    (ModuleCat.restrictScalars (algebraMap R (AdicCompletion I R))).PreservesHomology where
  preservesKernels f := inferInstance
  preservesCokernels f := inferInstance

def coefficientCompletedUnderlyingHomologyIso
    (C : CochainComplex (ModuleCat R) ℕ) (q : ℕ) :
    (coefficientCompletedUnderlyingCochainComplex R I C).homology q ≅
      (ModuleCat.restrictScalars (algebraMap R (AdicCompletion I R))).obj
        ((coefficientCompletedCochainComplex R I C).homology q) :=
  ((coefficientCompletedCochainComplex R I C).sc q).mapHomologyIso
    (ModuleCat.restrictScalars (algebraMap R (AdicCompletion I R)))

theorem coefficientCompletedUnderlyingHomologyIso_cycleClass
    (C : CochainComplex (ModuleCat R) ℕ) (q : ℕ) :
    (coefficientCompletedUnderlyingCochainComplex R I C).homologyπ q ≫
      (coefficientCompletedUnderlyingHomologyIso R I C q).hom =
    ((((coefficientCompletedCochainComplex R I C).sc q).homologyData.left.map
      (ModuleCat.restrictScalars (algebraMap R (AdicCompletion I R)))).cyclesIso).hom ≫
      (ModuleCat.restrictScalars (algebraMap R (AdicCompletion I R))).map
        ((coefficientCompletedCochainComplex R I C).sc q).homologyData.left.π :=
  ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom _ _

variable (N : ℕ) (n : ℤ)

def orderedLaurentCompletedReducedCochainEvaluation (a : ℕ) :
    coefficientCompletedUnderlyingCochainComplex R I (orderedLaurentWeightCochainComplex R N n) ⟶
      orderedLaurentWeightReducedCochainComplex R N n I a :=
  coefficientCompletedCochainEvaluation R I (orderedLaurentWeightCochainComplex R N n) a ≫
    (orderedLaurentWeightCochainQuotientIso R N n I a).hom

@[simp] theorem orderedLaurentCompletedReducedCochainEvaluation_apply
    (a q : ℕ) (x : AdicCompletion I (OrderedLaurentWeightTerm R N (q+1) n)) :
    (orderedLaurentCompletedReducedCochainEvaluation R I N n a).f q x =
      orderedLaurentWeightCoefficientQuotientEquiv R N (q+1) n (I ^ a) (x.val a) := rfl

theorem orderedLaurentCompletedReducedCochainEvaluation_transition
    {a b : ℕ} (hab : a ≤ b) :
    orderedLaurentCompletedReducedCochainEvaluation R I N n b ≫
      orderedLaurentNativeReducedTransition R I N n hab =
        orderedLaurentCompletedReducedCochainEvaluation R I N n a := by
  unfold orderedLaurentCompletedReducedCochainEvaluation orderedLaurentNativeReducedTransition
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,coefficientCompletedCochainEvaluation_transition]

def orderedLaurentCompletedNativeHomologyEvaluation (a q : ℕ) :
    (ModuleCat.restrictScalars (algebraMap R (AdicCompletion I R))).obj
      ((coefficientCompletedCochainComplex R I (orderedLaurentWeightCochainComplex R N n)).homology q) ⟶
      (orderedLaurentWeightReducedCochainComplex R N n I a).homology q :=
  (coefficientCompletedUnderlyingHomologyIso R I (orderedLaurentWeightCochainComplex R N n) q).inv ≫
    HomologicalComplex.homologyMap (orderedLaurentCompletedReducedCochainEvaluation R I N n a) q

theorem orderedLaurentCompletedNativeHomologyEvaluation_transition
    {a b : ℕ} (hab : a ≤ b) (q : ℕ) :
    orderedLaurentCompletedNativeHomologyEvaluation R I N n b q ≫
      HomologicalComplex.homologyMap (orderedLaurentNativeReducedTransition R I N n hab) q =
        orderedLaurentCompletedNativeHomologyEvaluation R I N n a q := by
  unfold orderedLaurentCompletedNativeHomologyEvaluation
  rw [Category.assoc]
  congr 1
  change (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) q).map _ ≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) q).map _ = _
  rw [← Functor.map_comp,orderedLaurentCompletedReducedCochainEvaluation_transition]
  rfl

end VasiuICM
#print axioms VasiuICM.coefficientCompletedUnderlyingHomologyIso
#print axioms VasiuICM.orderedLaurentCompletedNativeHomologyEvaluation_transition
