import RequestProject.Vasiu.CoefficientTensorCompletionAdditive
import RequestProject.Vasiu.FiniteBiproductNatTransIsIso
import RequestProject.Vasiu.OrderedLaurentShiftedCochainComparison

/-! Reduction of canonical theta for the actual finite shifted-free Laurent
complex to its single-weight instances. This transports the actual natural
transformation through the native finite biproduct and the checked literal
shifted cochain isomorphism, not an arbitrary homology-module equivalence. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (I : Ideal R)

theorem orderedLaurentShifted_theta_isIso_of_weights
    (hweight : ∀ (n : ℤ) (q : ℕ), IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) q))
    (J : Type) [Fintype J] (d : J → ℤ) (n : ℤ) (q : ℕ) :
    IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I
      (orderedLaurentShiftedCochainComplex R N d n)) q) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat (AdicCompletion I R))
    (ComplexShape.up ℕ) q
  let F := (coefficientTensorCompletionFunctor R I).mapHomologicalComplex (ComplexShape.up ℕ) ⋙ H
  let G := (coefficientCompletionFunctor R I).mapHomologicalComplex (ComplexShape.up ℕ) ⋙ H
  let α : F ⟶ G := Functor.whiskerRight
    ((coefficientTensorToCompletion R I).mapHomologicalComplex (ComplexShape.up ℕ)) H
  letI (j : J) : IsIso (α.app (orderedLaurentWeightCochainComplex R N (n-d j))) :=
    hweight (n-d j) q
  letI : IsIso (α.app (orderedLaurentShiftedBiproduct R N d n)) := by
    change IsIso (α.app (⨁ (fun j : J => orderedLaurentWeightCochainComplex R N (n-d j))))
    exact natTrans_isIso_app_finite_biproduct α
      (fun j : J => orderedLaurentWeightCochainComplex R N (n-d j))
  exact natTrans_isIso_app_transport α (orderedLaurentShiftedCochainIso R N d n)

end VasiuICM
#print axioms VasiuICM.orderedLaurentShifted_theta_isIso_of_weights
