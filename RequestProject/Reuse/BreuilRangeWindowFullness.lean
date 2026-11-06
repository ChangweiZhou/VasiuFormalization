import RequestProject.Reuse.RingHomTensorSemilinearExt
import Mathlib.LinearAlgebra.Quotient.Basic

/-! UNCOMPILED fullness from an arbitrary native ambient range-window morphism.
No tensor form for the ambient map is supplied. -/
noncomputable section
namespace VasiuICM
universe uA uQ uR

theorem breuilRangeWindow_existsUnique_originalMorphism :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A)
      (Q : Type uQ) [AddCommGroup Q] [Module A Q]
      (R : Type uR) [AddCommGroup R] [Module A R],
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    letI := ringHomTensorAddCommGroup A A σ R
    letI := ringHomTensorTargetModule A A σ R
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R)
      (D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ Q)
      (D' : LinearMap.range φ' →ₛₗ[σ] ringHomTensorCarrier A A σ R)
      (g : ringHomTensorCarrier A A σ Q →ₗ[A] ringHomTensorCarrier A A σ R),
    Function.Injective φ' →
    (∀ q, D (φ.rangeRestrict q) = ringHomTensorTmul A A σ Q 1 q) →
    (∀ r, D' (φ'.rangeRestrict r) = ringHomTensorTmul A A σ R 1 r) →
    (∀ q : LinearMap.range φ, g (q : ringHomTensorCarrier A A σ Q) ∈ LinearMap.range φ') →
    (∀ (q : LinearMap.range φ) (q' : LinearMap.range φ'),
      (q' : ringHomTensorCarrier A A σ R) = g (q : ringHomTensorCarrier A A σ Q) →
      g (D q) = D' q') →
    ∃! f : Q →ₗ[A] R,
      ringHomTensorMap A A σ Q R f = g ∧ (∀ q, g (φ q) = φ' (f q)) := by
  intro A _ σ Q _ _ R _ _
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  letI := ringHomTensorAddCommGroup A A σ R
  letI := ringHomTensorTargetModule A A σ R
  intro φ φ' D D' g hinj hD hD' hg hcomm
  let h : LinearMap.range φ →ₗ[A] LinearMap.range φ' :=
    (g.comp (LinearMap.range φ).subtype).codRestrict (LinearMap.range φ') hg
  let er : R ≃ₗ[A] LinearMap.range φ' := LinearEquiv.ofInjective φ' hinj
  let f : Q →ₗ[A] R := (er.symm.toLinearMap.comp h).comp φ.rangeRestrict
  have hfr (q : Q) : φ'.rangeRestrict (f q) = h (φ.rangeRestrict q) := by
    change er (er.symm (h (φ.rangeRestrict q))) = h (φ.rangeRestrict q)
    exact er.apply_symm_apply _
  have hphi (q : Q) : g (φ q) = φ' (f q) :=
    (congrArg Subtype.val (hfr q)).symm
  have htensor : ringHomTensorMap A A σ Q R f = g := by
    apply ringHomTensorSemilinear_ext_tmul_one A A σ Q (ringHomTensorCarrier A A σ R) (RingHom.id A)
    intro q
    rw [ringHomTensorMap_tmul]
    have hd := hcomm (φ.rangeRestrict q) (h (φ.rangeRestrict q)) rfl
    rw [hD, ← hfr q, hD'] at hd
    exact hd.symm
  refine ⟨f,⟨htensor,hphi⟩,?_⟩
  intro f' hf'
  apply LinearMap.ext
  intro q
  apply hinj
  exact (hf'.2 q).symm.trans (hphi q)

end VasiuICM
#print axioms VasiuICM.breuilRangeWindow_existsUnique_originalMorphism
