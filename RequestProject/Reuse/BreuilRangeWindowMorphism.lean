import RequestProject.Reuse.RingHomScalarExtensionData

/-! UNCOMPILED reverse range-window morphism from the original Breuil square.
The companion square is derived by injectivity, not supplied. -/
noncomputable section
namespace VasiuICM
universe uA uQ uR

theorem breuilRangeWindow_morphismSquares :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A) (E : A)
      (Q : Type uQ) [AddCommGroup Q] [Module A Q]
      (R : Type uR) [AddCommGroup R] [Module A R],
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    letI := ringHomTensorAddCommGroup A A σ R
    letI := ringHomTensorTargetModule A A σ R
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ψ : ringHomTensorCarrier A A σ Q →ₗ[A] Q)
      (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R)
      (ψ' : ringHomTensorCarrier A A σ R →ₗ[A] R)
      (D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ Q)
      (F : ringHomTensorCarrier A A σ Q →ₛₗ[σ] ringHomTensorCarrier A A σ Q)
      (D' : LinearMap.range φ' →ₛₗ[σ] ringHomTensorCarrier A A σ R)
      (F' : ringHomTensorCarrier A A σ R →ₛₗ[σ] ringHomTensorCarrier A A σ R)
      (f : Q →ₗ[A] R),
    Function.Injective φ' →
    (∀ z, φ (ψ z) = E • z) →
    (∀ z, φ' (ψ' z) = E • z) →
    (∀ q, D (φ.rangeRestrict q) = ringHomTensorTmul A A σ Q 1 q) →
    (∀ r, D' (φ'.rangeRestrict r) = ringHomTensorTmul A A σ R 1 r) →
    (∀ z, F z = ringHomTensorTmul A A σ Q 1 (ψ z)) →
    (∀ z, F' z = ringHomTensorTmul A A σ R 1 (ψ' z)) →
    let fσ := ringHomTensorMap A A σ Q R f
    (∀ q, fσ (φ q) = φ' (f q)) →
      (∀ z, f (ψ z) = ψ' (fσ z)) ∧
      ∃ h : LinearMap.range φ →ₗ[A] LinearMap.range φ',
        (∀ q, (h q : ringHomTensorCarrier A A σ R) = fσ (q : ringHomTensorCarrier A A σ Q)) ∧
        (∀ q, h (φ.rangeRestrict q) = φ'.rangeRestrict (f q)) ∧
        (∀ q, fσ (D q) = D' (h q)) ∧
        (∀ z, fσ (F z) = F' (fσ z)) := by
  intro A _ σ E Q _ _ R _ _
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  letI := ringHomTensorAddCommGroup A A σ R
  letI := ringHomTensorTargetModule A A σ R
  intro φ ψ φ' ψ' D F D' F' f hinj hp hp' hD hD' hF hF' fσ hφ
  have hψ (z) : f (ψ z) = ψ' (fσ z) := by
    apply hinj
    rw [← hφ, hp, map_smul, hp']
  have hmem (q : LinearMap.range φ) : fσ (q : ringHomTensorCarrier A A σ Q) ∈ LinearMap.range φ' := by
    obtain ⟨x, hx⟩ := q.property
    exact ⟨f x, (hφ x).symm.trans (congrArg fσ hx)⟩
  let h : LinearMap.range φ →ₗ[A] LinearMap.range φ' :=
    (fσ.comp (LinearMap.range φ).subtype).codRestrict (LinearMap.range φ') hmem
  have hread (q : Q) : h (φ.rangeRestrict q) = φ'.rangeRestrict (f q) := by
    apply Subtype.ext
    exact hφ q
  refine ⟨hψ,h,fun _ => rfl,hread,?_,?_⟩
  · intro q
    obtain ⟨x,hx⟩ := q.property
    have hq : φ.rangeRestrict x = q := Subtype.ext hx
    rw [← hq,hread,hD,hD']
    exact ringHomTensorMap_tmul A A σ Q R f 1 x
  · intro z
    rw [hF,hF']
    change ringHomTensorMap A A σ Q R f (ringHomTensorTmul A A σ Q 1 (ψ z)) = _
    rw [ringHomTensorMap_tmul,hψ]

end VasiuICM
#print axioms VasiuICM.breuilRangeWindow_morphismSquares
