import RequestProject.Reuse.PrincipalNormalRepresentationInverse
import Mathlib.LinearAlgebra.Quotient.Basic

/-! UNCOMPILED: explicit forward principal-normal operator construction.
No group-to-window association or reverse classification is asserted. -/
noncomputable section
namespace VasiuICM
universe uA uL uT uI

theorem principalNormalOperators_exists_breuilPair :
    ∀ (A : Type uA) (L : Type uL) (T : Type uT)
      [CommRing A] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
      (E : A) (σ : A →+* A) (hE : IsSMulRegular T E)
      (O : PrincipalNormalOperators A L T E σ)
      (ι : Type uI) (b : Module.Basis ι A (L × T)) [Finite ι],
    letI := ringHomTensorAddCommGroup A A σ (L × T)
    letI := ringHomTensorTargetModule A A σ (L × T)
    let U := principalNormalRepresentationLinearEquiv A L T E σ hE O b
    ∃ (φ : (L × T) →ₗ[A] ringHomTensorCarrier A A σ (L × T))
      (ψ : ringHomTensorCarrier A A σ (L × T) →ₗ[A] (L × T)),
      ψ.comp φ = E • (LinearMap.id : (L × T) →ₗ[A] (L × T)) ∧
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ (L × T) →ₗ[A]
        ringHomTensorCarrier A A σ (L × T)) ∧
      Function.Injective φ ∧
      (∀ z : ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ, E • z = 0) ∧
      (∀ q : LinearMap.range (principalNormalMap A L T E),
        φ ((principalNormalCoordinateEquiv A L T E hE).symm q) = U.symm q.val) := by
  intro A L T _ _ _ _ _ E σ hE O ι b _
  letI := ringHomTensorAddCommGroup A A σ (L × T)
  letI := ringHomTensorTargetModule A A σ (L × T)
  intro U
  let j := principalNormalMap A L T E
  let c : (L × T) →ₗ[A] (L × T) :=
    { toFun := fun z => (E • z.1, z.2)
      map_add' := by intro z w; simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
      map_smul' := by
        intro a z
        change (E • (a • z.1), a • z.2) = (a • (E • z.1), a • z.2)
        rw [smul_comm E a] }
  let φ := U.symm.toLinearMap.comp j
  let ψ := c.comp U.toLinearMap
  have hcj : ∀ z, c (j z) = E • z := by
    intro z
    rfl
  have hjc : ∀ z, j (c z) = E • z := by
    intro z
    rfl
  have hψφ : ∀ z, ψ (φ z) = E • z := by
    intro z
    change c (U (U.symm (j z))) = E • z
    rw [LinearEquiv.apply_symm_apply, hcj]
  have hφψ : ∀ z, φ (ψ z) = E • z := by
    intro z
    change U.symm (j (c (U z))) = E • z
    rw [hjc, map_smul, LinearEquiv.symm_apply_apply]
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · exact LinearMap.ext hψφ
  · exact LinearMap.ext hφψ
  · exact U.symm.injective.comp (principalNormalMap_injective A L T E hE)
  · intro z
    obtain ⟨w, rfl⟩ := (LinearMap.range φ).mkQ_surjective z
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range φ)).mpr
    exact ⟨ψ w, hφψ w⟩
  · intro q
    change U.symm (principalNormalMap A L T E
      ((principalNormalCoordinateEquiv A L T E hE).symm q)) = U.symm q.val
    apply congrArg U.symm
    exact congrArg Subtype.val ((principalNormalCoordinateEquiv A L T E hE).apply_symm_apply q)

end VasiuICM
#print axioms VasiuICM.principalNormalOperators_exists_breuilPair
