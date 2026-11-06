import RequestProject.Reuse.BreuilPairInverseComparison
import RequestProject.Reuse.NativeTensorMorphismFunctorial

/-! UNCOMPILED comparison of two coordinate pairs over one original pair.
No equality of coordinate carriers or category equivalence is asserted. -/
noncomputable section
namespace VasiuICM
universe uA uV uW uQ uX

theorem breuilPair_choiceComparison :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A)
      (V : Type uV) [AddCommGroup V] [Module A V]
      (W : Type uW) [AddCommGroup W] [Module A W]
      (Q : Type uQ) [AddCommGroup Q] [Module A Q]
      (a1 : V ≃ₗ[A] Q) (a2 : W ≃ₗ[A] Q),
    letI := ringHomTensorAddCommGroup A A σ V
    letI := ringHomTensorTargetModule A A σ V
    letI := ringHomTensorAddCommGroup A A σ W
    letI := ringHomTensorTargetModule A A σ W
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ1 : V →ₗ[A] ringHomTensorCarrier A A σ V)
      (ψ1 : ringHomTensorCarrier A A σ V →ₗ[A] V)
      (φ2 : W →ₗ[A] ringHomTensorCarrier A A σ W)
      (ψ2 : ringHomTensorCarrier A A σ W →ₗ[A] W)
      (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ψ : ringHomTensorCarrier A A σ Q →ₗ[A] Q),
    let a1σ := ringHomTensorMap A A σ V Q a1.toLinearMap
    let a2σ := ringHomTensorMap A A σ W Q a2.toLinearMap
    (∀ v, a1σ (φ1 v) = φ (a1 v)) →
    (∀ z, a1 (ψ1 z) = ψ (a1σ z)) →
    (∀ w, a2σ (φ2 w) = φ (a2 w)) →
    (∀ z, a2 (ψ2 z) = ψ (a2σ z)) →
    let c := a1.trans a2.symm
    let cσ := ringHomTensorMap A A σ V W c.toLinearMap;
      (∀ v, a2 (c v) = a1 v) ∧
      cσ = (ringHomTensorMap A A σ Q W a2.symm.toLinearMap).comp a1σ ∧
      (∀ v, cσ (φ1 v) = φ2 (c v)) ∧
      (∀ z, c (ψ1 z) = ψ2 (cσ z)) ∧
      (∀ d : V →ₗ[A] W, (∀ v, a2 (d v) = a1 v) → d = c.toLinearMap) := by
  intro A _ σ V _ _ W _ _ Q _ _ a1 a2
  letI := ringHomTensorAddCommGroup A A σ V
  letI := ringHomTensorTargetModule A A σ V
  letI := ringHomTensorAddCommGroup A A σ W
  letI := ringHomTensorTargetModule A A σ W
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  intro φ1 ψ1 φ2 ψ2 φ ψ a1σ a2σ hφ1 hψ1 hφ2 hψ2 c cσ
  obtain ⟨hba,hab,hφback,hψback⟩ :=
    breuilPair_inverseComparison A σ W Q a2 φ2 ψ2 φ ψ hφ2 hψ2
  have hcs : cσ = (ringHomTensorMap A A σ Q W a2.symm.toLinearMap).comp a1σ :=
    ringHomTensorMap_comp A A σ V Q W a1.toLinearMap a2.symm.toLinearMap
  refine ⟨?_,hcs,?_,?_,?_⟩
  · intro v
    exact a2.apply_symm_apply (a1 v)
  · intro v
    rw [hcs]
    change ringHomTensorMap A A σ Q W a2.symm.toLinearMap (a1σ (φ1 v)) = φ2 (a2.symm (a1 v))
    rw [hφ1,hφback]
  · intro z
    rw [hcs]
    change a2.symm (a1 (ψ1 z)) = ψ2 (ringHomTensorMap A A σ Q W a2.symm.toLinearMap (a1σ z))
    rw [hψ1,hψback]
  · intro d hd
    apply LinearMap.ext
    intro v
    apply a2.injective
    exact (hd v).trans (a2.apply_symm_apply (a1 v)).symm

theorem breuilChoiceComparison_coherence
    (A : Type uA) [CommRing A] (σ : A →+* A)
    (V : Type uV) [AddCommGroup V] [Module A V]
    (W : Type uW) [AddCommGroup W] [Module A W]
    (X : Type uX) [AddCommGroup X] [Module A X]
    (Q : Type uQ) [AddCommGroup Q] [Module A Q]
    (a1 : V ≃ₗ[A] Q) (a2 : W ≃ₗ[A] Q) (a3 : X ≃ₗ[A] Q) :
    letI := ringHomTensorAddCommGroup A A σ V
    letI := ringHomTensorTargetModule A A σ V
    letI := ringHomTensorAddCommGroup A A σ W
    letI := ringHomTensorTargetModule A A σ W
    letI := ringHomTensorAddCommGroup A A σ X
    letI := ringHomTensorTargetModule A A σ X
    a1.trans a1.symm = LinearEquiv.refl A V ∧
    (a1.trans a2.symm).symm = a2.trans a1.symm ∧
    (a1.trans a2.symm).trans (a2.trans a3.symm) = a1.trans a3.symm ∧
    ringHomTensorMap A A σ V X (a1.trans a3.symm).toLinearMap =
      (ringHomTensorMap A A σ W X (a2.trans a3.symm).toLinearMap).comp
        (ringHomTensorMap A A σ V W (a1.trans a2.symm).toLinearMap) := by
  letI := ringHomTensorAddCommGroup A A σ V
  letI := ringHomTensorTargetModule A A σ V
  letI := ringHomTensorAddCommGroup A A σ W
  letI := ringHomTensorTargetModule A A σ W
  letI := ringHomTensorAddCommGroup A A σ X
  letI := ringHomTensorTargetModule A A σ X
  have hc : (a1.trans a2.symm).trans (a2.trans a3.symm) = a1.trans a3.symm := by
    ext v
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine ⟨?_,?_,hc,?_⟩
  · ext v
    exact a1.symm_apply_apply v
  · rfl
  · rw [← hc]
    exact ringHomTensorMap_comp A A σ V W X
      (a1.trans a2.symm).toLinearMap (a2.trans a3.symm).toLinearMap

end VasiuICM
#print axioms VasiuICM.breuilPair_choiceComparison
#print axioms VasiuICM.breuilChoiceComparison_coherence
