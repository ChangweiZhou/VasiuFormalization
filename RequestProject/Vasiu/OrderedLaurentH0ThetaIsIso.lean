import RequestProject.Vasiu.OrderedLaurentH0ThetaSquare

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 30000000

/-! The canonical tensor-to-completion cochain map is an isomorphism on
actual free H0 over a noetherian coefficient ring. This uses the proved
representative square, not freeness alone or an arbitrary chosen H0 iso. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ) (n : ℤ) (I : Ideal R)

theorem orderedLaurentH0Theta_isIso (hN : 0 < N) :
    IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) 0) := by
  let C := orderedLaurentWeightCochainComplex R N n
  letI : Module.Finite R (C.homology 0) := orderedLaurentWeightHomology_zero_finite R n hN
  let e := coefficientTensorCompletionHomologyIso R I C 0
  let θ := HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I C) 0
  haveI : IsIso ((coefficientTensorToCompletion R I).app (C.homology 0)) := by
    change IsIso ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I (C.homology 0)).toModuleIso.hom)
    infer_instance
  by_cases h : N = 1
  · subst N
    have hs := orderedLaurentOneChartH0Theta_square R n I
    have heq : θ = e.hom ≫ (coefficientTensorToCompletion R I).app (C.homology 0) ≫
        (orderedLaurentOneChartNativeH0CompletionComparison R n I).toModuleIso.hom := by
      calc
        θ = e.hom ≫ (e.inv ≫ θ) := by simp
        _ = _ := by rw [hs]
    let E := e ≪≫ asIso ((coefficientTensorToCompletion R I).app (C.homology 0)) ≪≫
      (orderedLaurentOneChartNativeH0CompletionComparison R n I).toModuleIso
    have hE : θ = E.hom := heq
    change IsIso θ
    rw [hE]
    infer_instance
  · have hgt : 1 < N := by omega
    have hs := orderedLaurentH0Theta_square R N n I hgt
    have heq : θ = e.hom ≫ (coefficientTensorToCompletion R I).app (C.homology 0) ≫
        (orderedLaurentNativeH0CompletionComparison R N n I hgt).toModuleIso.hom := by
      calc
        θ = e.hom ≫ (e.inv ≫ θ) := by simp
        _ = _ := by rw [hs]
    let E := e ≪≫ asIso ((coefficientTensorToCompletion R I).app (C.homology 0)) ≪≫
      (orderedLaurentNativeH0CompletionComparison R N n I hgt).toModuleIso
    have hE : θ = E.hom := heq
    change IsIso θ
    rw [hE]
    infer_instance

end VasiuICM
#print axioms VasiuICM.orderedLaurentH0Theta_isIso
