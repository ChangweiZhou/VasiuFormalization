import RequestProject.Vasiu.ProjectiveFormalFreeTopThetaIso
import RequestProject.Vasiu.OrderedLaurentCompletedMiddleHomologyZero
import RequestProject.Vasiu.OrderedLaurentMappedAboveBoundHomologyZero

/-! Actual single-weight tensor-to-completion comparison in positive
degrees. Degree zero is isolated as the one remaining explicit input to
the final assembly, to be supplied by the independent actual H0 proof. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (N : ℕ) (n : ℤ) (I : Ideal R)

theorem orderedLaurentOriginalMiddleHomology_isZero (q : ℕ) (hq : q+2 < N) :
    IsZero ((orderedLaurentWeightCochainComplex R N n).homology (q+1)) := by
  let K := orderedLaurentWeightCochainComplex R N n
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [K.exactAt_iff' q (q+1) (q+2) (CochainComplex.prev_nat_succ q)
    (CochainComplex.next ℕ (q+1))]
  let S := K.sc' q (q+1) (q+2)
  change S.Exact
  have hf : S.f.hom = orderedLaurentWeightDifferential R N (q+1) n :=
    congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R N n q)
  have hg : S.g.hom = orderedLaurentWeightDifferential R N (q+2) n :=
    congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R N n (q+1))
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker,hf,hg]
  exact orderedLaurentWeightDifferential_range_eq_ker R hq n

theorem orderedLaurentMiddleTheta_homologyMap_isIso (q : ℕ) (hq : q+2 < N) :
    IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) (q+1)) := by
  have hsource := IsZero.of_iso
    ((coefficientTensorCompletionFunctor R I).map_isZero
      (orderedLaurentOriginalMiddleHomology_isZero R N n q hq))
    (coefficientTensorCompletionHomologyIso R I (orderedLaurentWeightCochainComplex R N n) (q+1))
  have htarget := orderedLaurentCompletedMiddleHomology_isZero R N n I q hq
  rw [hsource.eq_of_src (HomologicalComplex.homologyMap
    (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) (q+1)) 0]
  exact (isIsoZero_iff_source_target_isZero _ _).mpr ⟨hsource,htarget⟩

theorem orderedLaurentAboveTheta_homologyMap_isIso (k : ℕ) (hk : N ≤ k) :
    IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) k) := by
  have hsource := orderedLaurentMappedAboveBoundHomology_isZero R (AdicCompletion I R)
    (coefficientTensorCompletionFunctor R I) N n k hk
  have htarget := orderedLaurentMappedAboveBoundHomology_isZero R (AdicCompletion I R)
    (coefficientCompletionFunctor R I) N n k hk
  rw [hsource.eq_of_src (HomologicalComplex.homologyMap
    (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) k) 0]
  exact (isIsoZero_iff_source_target_isZero _ _).mpr ⟨hsource,htarget⟩

theorem orderedLaurentPositiveTheta_homologyMap_isIso (q : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) (q+1)) := by
  rcases lt_trichotomy (q+2) N with hlt | heq | hgt
  · exact orderedLaurentMiddleTheta_homologyMap_isIso R N n I q hlt
  · subst N
    exact orderedLaurentTopTheta_homologyMap_isIso R I q n
  · exact orderedLaurentAboveTheta_homologyMap_isIso R N n I (q+1) (by omega)

theorem orderedLaurentTheta_homologyMap_isIso_of_h0
    (h0 : IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) 0))
    (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) k) := by
  cases k with
  | zero => exact h0
  | succ q => exact orderedLaurentPositiveTheta_homologyMap_isIso R N n I q

end VasiuICM
#print axioms VasiuICM.orderedLaurentPositiveTheta_homologyMap_isIso
#print axioms VasiuICM.orderedLaurentTheta_homologyMap_isIso_of_h0
