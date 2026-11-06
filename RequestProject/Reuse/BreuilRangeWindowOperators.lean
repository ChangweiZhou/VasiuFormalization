import Mathlib.Algebra.Module.Torsion.Basic
import RequestProject.Reuse.BreuilCokernelReversePair
import RequestProject.Reuse.PrincipalDividedFrobenius
import RequestProject.Reuse.ScalarExtensionSemilinear

/-! UNCOMPILED actual range-window operators from a Breuil map.
This constructs operators, not a group realization or a normal decomposition. -/
noncomputable section
namespace VasiuICM
universe uA uQ uI

theorem breuilCokernel_exists_rangeWindowOperators :
    ∀ (A : Type uA) [CommRing A] [IsDomain A]
      (Q : Type uQ) [AddCommGroup Q] [Module A Q]
      (ι : Type uI) (b : Module.Basis ι A Q) [Finite ι]
      (E : A) (hE : E ≠ 0) (σ : A →+* A),
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ht : Module.IsTorsionBy A
        (ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ) E),
    ∃ ψ : ringHomTensorCarrier A A σ Q →ₗ[A] Q,
    ∃ D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ Q,
    ∃ F : ringHomTensorCarrier A A σ Q →ₛₗ[σ] ringHomTensorCarrier A A σ Q,
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ Q →ₗ[A]
        ringHomTensorCarrier A A σ Q) ∧
      ψ.comp φ = E • (LinearMap.id : Q →ₗ[A] Q) ∧
      (∀ q : Q, D (φ.rangeRestrict q) = ringHomTensorTmul A A σ Q 1 q) ∧
      (∀ v, F v = ringHomTensorTmul A A σ Q 1 (ψ v)) ∧
      (∀ v, E • v ∈ LinearMap.range φ) ∧
      (∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier A A σ Q)
        (q : LinearMap.range φ), (q : ringHomTensorCarrier A A σ Q) = (a : A) • v →
        D q = principalDividedFrobenius A E hE σ a • F v) ∧
      Submodule.span A (Set.range D) = ⊤ := by
  intro A _ _ Q _ _ ι b _ E hE σ
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  intro φ ht
  obtain ⟨hinj, ψ, hpair, huniq⟩ := breuilCokernel_existsUnique_reversePair
    A Q ι b E hE σ φ (fun z => ht (x := z))
  let eRange : Q ≃ₗ[A] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  let T : Q →ₛₗ[σ] ringHomTensorCarrier A A σ Q :=
    ringHomTensorSemilinear A A σ Q (ringHomTensorCarrier A A σ Q) LinearMap.id
  let D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ Q :=
    T.comp eRange.symm.toLinearMap
  let F : ringHomTensorCarrier A A σ Q →ₛₗ[σ] ringHomTensorCarrier A A σ Q :=
    T.comp ψ
  have hφψ : ∀ v, φ (ψ v) = E • v := fun v => LinearMap.congr_fun hpair.1 v
  have hDread : ∀ q : Q, D (φ.rangeRestrict q) = ringHomTensorTmul A A σ Q 1 q := by
    intro q
    change T (eRange.symm (eRange q)) = ringHomTensorTmul A A σ Q 1 q
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hFread : ∀ v, F v = ringHomTensorTmul A A σ Q 1 (ψ v) := by
    intro v
    rfl
  have hcontain : ∀ v, E • v ∈ LinearMap.range φ := by
    intro v
    exact ⟨ψ v, hφψ v⟩
  have hact : ∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier A A σ Q)
      (q : LinearMap.range φ), (q : ringHomTensorCarrier A A σ Q) = (a : A) • v →
      D q = principalDividedFrobenius A E hE σ a • F v := by
    intro a v q hq
    let a₀ := (principalIdealCoordinateEquiv A E hE).symm a
    have hv : φ (a₀ • ψ v) = (q : ringHomTensorCarrier A A σ Q) := by
      rw [map_smul, hφψ, smul_smul]
      change (((principalIdealCoordinateEquiv A E hE).symm a) * E) • v = q.val
      rw [principalIdealCoordinateEquiv_symm_mul]
      exact hq.symm
    have hinv : eRange.symm q = a₀ • ψ v := by
      apply hinj
      change φ ((LinearEquiv.ofInjective φ hinj).symm q) = φ (a₀ • ψ v)
      rw [LinearEquiv.ofInjective_symm_apply]
      exact hv.symm
    change T (eRange.symm q) = principalDividedFrobenius A E hE σ a • T (ψ v)
    rw [hinv, map_smulₛₗ]
    rfl
  have hrange : Set.range D = Set.range T := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨eRange.symm q, rfl⟩
    · rintro ⟨q, rfl⟩
      refine ⟨eRange q, ?_⟩
      change T (eRange.symm (eRange q)) = T q
      rw [LinearEquiv.symm_apply_apply]
  have hspan : Submodule.span A (Set.range D) = ⊤ := by
    rw [hrange]
    exact ringHomTensorSemilinear_span A A σ Q (ringHomTensorCarrier A A σ Q)
      (LinearEquiv.refl A (ringHomTensorCarrier A A σ Q))
  exact ⟨ψ, D, F, hpair.1, hpair.2, hDread, hFread, hcontain, hact, hspan⟩

end VasiuICM
#print axioms VasiuICM.breuilCokernel_exists_rangeWindowOperators
