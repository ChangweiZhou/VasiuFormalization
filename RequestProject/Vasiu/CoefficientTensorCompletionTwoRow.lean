import RequestProject.Vasiu.CoefficientTensorCompletionExact
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Canonical comparison of actual tensor/completed short exact rows.
The bounded two-syzygy step uses one epi calculation followed by the native
iso criterion; it does not assume same-degree comparison for the next kernel.
Completed exactness and canonical free comparisons remain explicit inputs. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R)

abbrev coefficientTensorCompletionRowMap
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ)) :=
  S.mapNatTrans ((coefficientTensorToCompletion R I).mapHomologicalComplex (ComplexShape.up ℕ))

theorem coefficientTensorCompletion_row_epi
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ))
    (hS : S.ShortExact)
    (hSc : (S.map ((coefficientCompletionFunctor R I).mapHomologicalComplex
      (ComplexShape.up ℕ))).ShortExact)
    (q : ℕ)
    (hF : Epi (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I S.X₂) q))
    (hA : Epi (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I S.X₁) (q+1)))
    (hFnext : Mono (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I S.X₂) (q+1))) :
    Epi (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I S.X₃) q) := by
  apply HomologicalComplex.HomologySequence.epi_homologyMap_τ₃
    (coefficientTensorCompletionRowMap R I S)
    (coefficientTensorCompletion_cochain_shortExact R I S hS) hSc q hF
  · intro j hj
    change q+1 = j at hj
    subst j
    exact hA
  · intro j hj
    change q+1 = j at hj
    subst j
    exact hFnext

/-- T presents the actual left term of S. Only comparisons one degree higher
are required for the non-free terms; same-degree epi is PRODUCED via T. -/
theorem coefficientTensorCompletion_twoRow_iso
    (S T : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ))
    (hS : S.ShortExact) (hT : T.ShortExact)
    (hSc : (S.map ((coefficientCompletionFunctor R I).mapHomologicalComplex
      (ComplexShape.up ℕ))).ShortExact)
    (hTc : (T.map ((coefficientCompletionFunctor R I).mapHomologicalComplex
      (ComplexShape.up ℕ))).ShortExact)
    (hlink : T.X₃ = S.X₁) (q : ℕ)
    (hF : IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I S.X₂) q))
    (hFnext : Mono (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I S.X₂) (q+1)))
    (hG : Epi (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I T.X₂) q))
    (hGnext : Mono (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I T.X₂) (q+1)))
    (hA : IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I S.X₁) (q+1)))
    (hD : Epi (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I T.X₁) (q+1))) :
    IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I S.X₃) q) := by
  have hAepi := coefficientTensorCompletion_row_epi R I T hT hTc q hG hD hGnext
  rw [hlink] at hAepi
  apply HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
    (coefficientTensorCompletionRowMap R I S)
    (coefficientTensorCompletion_cochain_shortExact R I S hS) hSc q hAepi hF
  · intro j hj
    change q+1 = j at hj
    subst j
    exact hA
  · intro j hj
    change q+1 = j at hj
    subst j
    exact hFnext

end VasiuICM
#print axioms VasiuICM.coefficientTensorCompletion_row_epi
#print axioms VasiuICM.coefficientTensorCompletion_twoRow_iso
