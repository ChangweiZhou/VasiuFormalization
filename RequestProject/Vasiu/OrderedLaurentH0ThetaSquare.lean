import RequestProject.Vasiu.OrderedLaurentH0CompletionInclusion
import RequestProject.Vasiu.FirstZeroHomologyNaturalTransformation
import RequestProject.Vasiu.CoefficientTensorCompletionExact

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 3000000

/-! The ACTUAL H0 map of tensor-to-completion equals the canonical free H0
completion comparison after the native exact-tensor homology isomorphism.
The N>1 and N=1 cases retain their distinct genuine constructions. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ) (n : ℤ) (I : Ideal R)

theorem orderedLaurentH0Theta_square (hN : 1 < N) :
    (coefficientTensorCompletionHomologyIso R I (orderedLaurentWeightCochainComplex R N n) 0).inv ≫
      HomologicalComplex.homologyMap
        (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) 0 =
    (coefficientTensorToCompletion R I).app ((orderedLaurentWeightCochainComplex R N n).homology 0) ≫
      (orderedLaurentNativeH0CompletionComparison R N n I hN).toModuleIso.hom := by
  let C := orderedLaurentWeightCochainComplex R N n
  exact firstZeroHomology_naturalTransformation_square (C.sc 0) (cochainZeroIncoming_eq_zero C)
    (coefficientTensorCompletionFunctor R I) (coefficientCompletionFunctor R I)
    (coefficientTensorToCompletion R I)
    (by change (coefficientTensorCompletionFunctor R I).map (C.sc 0).f = 0
        rw [cochainZeroIncoming_eq_zero, Functor.map_zero])
    (by change (coefficientCompletionFunctor R I).map (C.sc 0).f = 0
        rw [cochainZeroIncoming_eq_zero, Functor.map_zero])
    (orderedLaurentNativeH0CompletionComparison R N n I hN).toModuleIso
    (orderedLaurentNativeH0CompletionComparison_inclusion R N n I hN)

theorem orderedLaurentOneChartH0Theta_square :
    (coefficientTensorCompletionHomologyIso R I (orderedLaurentWeightCochainComplex R 1 n) 0).inv ≫
      HomologicalComplex.homologyMap
        (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R 1 n)) 0 =
    (coefficientTensorToCompletion R I).app ((orderedLaurentWeightCochainComplex R 1 n).homology 0) ≫
      (orderedLaurentOneChartNativeH0CompletionComparison R n I).toModuleIso.hom := by
  let C := orderedLaurentWeightCochainComplex R 1 n
  exact firstZeroHomology_naturalTransformation_square (C.sc 0) (cochainZeroIncoming_eq_zero C)
    (coefficientTensorCompletionFunctor R I) (coefficientCompletionFunctor R I)
    (coefficientTensorToCompletion R I)
    (by change (coefficientTensorCompletionFunctor R I).map (C.sc 0).f = 0
        rw [cochainZeroIncoming_eq_zero, Functor.map_zero])
    (by change (coefficientCompletionFunctor R I).map (C.sc 0).f = 0
        rw [cochainZeroIncoming_eq_zero, Functor.map_zero])
    (orderedLaurentOneChartNativeH0CompletionComparison R n I).toModuleIso
    (orderedLaurentOneChartNativeH0CompletionComparison_inclusion R n I)

end VasiuICM
#print axioms VasiuICM.orderedLaurentH0Theta_square
#print axioms VasiuICM.orderedLaurentOneChartH0Theta_square
