import RequestProject.Vasiu.ProjectiveFormalFreeTopThetaProjection

-- Mathlib v4.34: unification in this file takes longer.
set_option maxHeartbeats 30000000

/-! The ACTUAL canonical tensor-to-completion morphism is an isomorphism
on native positive-top free Laurent homology. Equality with the explicit
comparison is proved on literal pure-tensor quotient classes. -/
noncomputable section
universe u
open CategoryTheory
open scoped TensorProduct
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : ℕ) (n : ℤ)

theorem orderedLaurentTopTheta_homologyMap_eq :
    HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R (q+2) n)) (q+1) =
    (coefficientTensorCompletionHomologyIso R I
      (orderedLaurentWeightCochainComplex R (q+2) n) (q+1)).hom ≫
      ModuleCat.ofHom (AdicCompletion.ofTensorProduct I
        ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1))) ≫
      (orderedLaurentPositiveTopCompletionComparison R q n I).toModuleIso.hom := by
  apply (cancel_epi (coefficientTensorCompletionHomologyIso R I
    (orderedLaurentWeightCochainComplex R (q+2) n) (q+1)).inv).mp
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  change (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R (q+2) n)) (q+1)).hom.comp
      (coefficientTensorCompletionHomologyIso R I
        (orderedLaurentWeightCochainComplex R (q+2) n) (q+1)).inv.hom =
    (orderedLaurentPositiveTopCompletionComparison R q n I).toLinearMap.comp
      (AdicCompletion.ofTensorProduct I
        ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)))
  apply LinearMap.ext
  intro w
  -- Mathlib v4.34: induct on the tensor through the `induction` tactic.
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r h =>
    obtain ⟨z,hz⟩ := (orderedLaurentTopBoundary R (q+1) n).mkQ_surjective
      (orderedLaurentPositiveTopHomologyQuotientEquiv R q n h)
    have he : (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).symm
        (Submodule.Quotient.mk z) = h := by
      change (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).symm
        ((orderedLaurentTopBoundary R (q+1) n).mkQ z) = h
      rw [hz,LinearEquiv.symm_apply_apply]
    rw [← he]
    exact orderedLaurentTopTheta_pureClass R I q n r z
  | add x y hx hy =>
    simp only [map_add,hx,hy]

theorem orderedLaurentTopTheta_homologyMap_isIso :
    IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R (q+2) n)) (q+1)) := by
  letI : Module.Finite R ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) :=
    orderedLaurentWeightHomology_succ_finite R n q
  let e := (coefficientTensorCompletionHomologyIso R I
      (orderedLaurentWeightCochainComplex R (q+2) n) (q+1)) ≪≫
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I
      ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1))).toModuleIso ≪≫
    (orderedLaurentPositiveTopCompletionComparison R q n I).toModuleIso
  have h : HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R (q+2) n)) (q+1) =
      e.hom := by
    rw [orderedLaurentTopTheta_homologyMap_eq]
    rfl
  rw [h]
  infer_instance

end VasiuICM
#print axioms VasiuICM.orderedLaurentTopTheta_homologyMap_eq
#print axioms VasiuICM.orderedLaurentTopTheta_homologyMap_isIso
