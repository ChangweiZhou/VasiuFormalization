import RequestProject.Vasiu.ProjectiveFormalFreeTopOpcyclesCoordinates
import RequestProject.Vasiu.CoefficientTensorCompletionExact
import RequestProject.Vasiu.ProjectiveFormalFreeTopCompletionPureClass

-- Mathlib v4.34: the homology naturality squares here unify much more slowly.
set_option maxHeartbeats 30000000

/-! Actual tensor-to-completion top-class projection, using the native
flat tensor homology isomorphism and literal quotient classes. -/
noncomputable section
universe u
open CategoryTheory
open scoped TensorProduct
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : ℕ) (n : ℤ)

private theorem originalTop_sc_g_zero :
    ((orderedLaurentWeightCochainComplex R (q+2) n).sc (q+1)).g = 0 := by
  change (orderedLaurentWeightCochainComplex R (q+2) n).d (q+1)
    ((ComplexShape.up ℕ).next (q+1)) = 0
  rw [CochainComplex.next,orderedLaurentWeightCochainComplex_d]
  apply ModuleCat.hom_ext
  exact orderedLaurentWeightDifferential_top_zero R (q+2) n

private theorem originalTop_classProjection :
    ((orderedLaurentWeightCochainComplex R (q+2) n).sc (q+1)).pOpcycles ≫
      (((orderedLaurentWeightCochainComplex R (q+2) n).sc (q+1)).asIsoHomologyι
        (originalTop_sc_g_zero R q n)).inv =
    ModuleCat.ofHom (orderedLaurentTopBoundary R (q+1) n).mkQ ≫
      (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).toModuleIso.inv := by
  let K := orderedLaurentWeightCochainComplex R (q+2) n
  let S := K.sc (q+1)
  let e := S.asIsoHomologyι (originalTop_sc_g_zero R q n)
  apply (cancel_mono e.hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply (cancel_mono (orderedLaurentOriginalTopOpcyclesIso R q n).hom).mp
  simp only [Category.assoc]
  change K.pOpcycles (q+1) ≫ (orderedLaurentOriginalTopOpcyclesIso R q n).hom =
    ModuleCat.ofHom (orderedLaurentTopBoundary R (q+1) n).mkQ ≫
      (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).toModuleIso.inv ≫
      (K.homologyι (q+1) ≫ (orderedLaurentOriginalTopOpcyclesIso R q n).hom)
  rw [← orderedLaurentOriginalTopEquiv_factor,Iso.inv_hom_id,Category.comp_id,
    orderedLaurentOriginalTopOpcyclesIso_projection]

theorem orderedLaurentTopTheta_projection :
    (coefficientTensorCompletionFunctor R I).map
      (ModuleCat.ofHom (orderedLaurentTopBoundary R (q+1) n).mkQ ≫
        (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).toModuleIso.inv) ≫
      (coefficientTensorCompletionHomologyIso R I
        (orderedLaurentWeightCochainComplex R (q+2) n) (q+1)).inv ≫
      HomologicalComplex.homologyMap
        (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R (q+2) n)) (q+1) ≫
      (orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I).toModuleIso.hom =
    (coefficientTensorToCompletion R I).app
      (ModuleCat.of R (OrderedLaurentWeightTerm R (q+2) (q+2) n)) ≫
      ModuleCat.ofHom (LinearMap.range
        (AdicCompletion.map I (orderedLaurentWeightDifferential R (q+2) (q+1) n))).mkQ := by
  let K := orderedLaurentWeightCochainComplex R (q+2) n
  have h := topClassProjection_naturalTransformation (K.sc (q+1))
    (coefficientTensorCompletionFunctor R I) (coefficientCompletionFunctor R I)
    (coefficientTensorToCompletion R I) (originalTop_sc_g_zero R q n)
  rw [originalTop_classProjection] at h
  have hh := congrArg (fun f => f ≫ (orderedLaurentCompletedTopOpcyclesIso R I q n).hom) h
  simp only [Category.assoc] at hh
  change (coefficientTensorCompletionFunctor R I).map
      (ModuleCat.ofHom (orderedLaurentTopBoundary R (q+1) n).mkQ ≫
        (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).toModuleIso.inv) ≫
      (coefficientTensorCompletionHomologyIso R I K (q+1)).inv ≫
      HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I K) (q+1) ≫
      ((coefficientCompletedCochainComplex R I K).homologyι (q+1) ≫
        (orderedLaurentCompletedTopOpcyclesIso R I q n).hom) =
    (coefficientTensorToCompletion R I).app (K.X (q+1)) ≫
      ((coefficientCompletedCochainComplex R I K).pOpcycles (q+1) ≫
        (orderedLaurentCompletedTopOpcyclesIso R I q n).hom) at hh
  rw [← orderedLaurentCompletedTopEquiv_factor,
    orderedLaurentCompletedTopOpcyclesIso_projection] at hh
  exact hh

theorem orderedLaurentTopTheta_pureClass
    (r : AdicCompletion I R) (z : OrderedLaurentWeightTerm R (q+2) (q+2) n) :
    HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R (q+2) n)) (q+1)
      ((coefficientTensorCompletionHomologyIso R I
        (orderedLaurentWeightCochainComplex R (q+2) n) (q+1)).inv
        (r ⊗ₜ[R] (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).symm
          (Submodule.Quotient.mk z))) =
    orderedLaurentPositiveTopCompletionComparison R q n I
      (AdicCompletion.ofTensorProduct I _
        (r ⊗ₜ[R] (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).symm
          (Submodule.Quotient.mk z))) := by
  apply (orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I).injective
  rw [orderedLaurentPositiveTopCompletionComparison_tensorClass]
  have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp
    (orderedLaurentTopTheta_projection R I q n)) (r ⊗ₜ[R] z)
  have hf : (coefficientTensorCompletionFunctor R I).map
      (ModuleCat.ofHom (orderedLaurentTopBoundary R (q+1) n).mkQ ≫
        (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).toModuleIso.inv)
      (r ⊗ₜ[R] z) =
      r ⊗ₜ[R] (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).symm
        (Submodule.Quotient.mk z) := by
    change TensorProduct.AlgebraTensorModule.map LinearMap.id _ (r ⊗ₜ[R] z) = _
    rw [TensorProduct.AlgebraTensorModule.map_tmul]
    rfl
  change orderedLaurentCompletedPositiveTopHomologyQuotientEquiv R q n I
    (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R (q+2) n)) (q+1)
      ((coefficientTensorCompletionHomologyIso R I
        (orderedLaurentWeightCochainComplex R (q+2) n) (q+1)).inv
        ((coefficientTensorCompletionFunctor R I).map
          (ModuleCat.ofHom (orderedLaurentTopBoundary R (q+1) n).mkQ ≫
            (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).toModuleIso.inv)
          (r ⊗ₜ[R] z)))) =
    Submodule.Quotient.mk (AdicCompletion.ofTensorProduct I _ (r ⊗ₜ[R] z)) at h
  rw [hf] at h
  exact h

end VasiuICM
#print axioms VasiuICM.orderedLaurentTopTheta_projection
#print axioms VasiuICM.orderedLaurentTopTheta_pureClass
