import RequestProject.Reuse.FrobeniusLinearizationBasis
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Quotient.Basic

/-! UNCOMPILED domain-only reverse operator-pair leaf. No freeness assertion
about the cokernel and no group/window classification. -/
noncomputable section
namespace VasiuICM
universe uA uQ uI

theorem breuilCokernel_existsUnique_reversePair :
    ∀ (A : Type uA) [CommRing A] [IsDomain A]
      (Q : Type uQ) [AddCommGroup Q] [Module A Q]
      (ι : Type uI) (b : Module.Basis ι A Q) [Finite ι]
      (E : A) (hE : E ≠ 0) (σ : A →+* A),
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q,
      (∀ z : ringHomTensorCarrier A A σ Q ⧸ LinearMap.range φ, E • z = 0) →
      Function.Injective φ ∧
      ∃! ψ : ringHomTensorCarrier A A σ Q →ₗ[A] Q,
        φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ Q →ₗ[A]
          ringHomTensorCarrier A A σ Q) ∧
        ψ.comp φ = E • (LinearMap.id : Q →ₗ[A] Q) := by
  intro A _ _ Q _ _ ι b _ E hE σ
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  intro φ htor
  let e := ringHomTensorBasisEquiv A σ Q b
  letI : Module.Free A Q := Module.Free.of_basis b
  letI : Module.Finite A Q := Module.Finite.of_basis b
  letI : Module.Free A (ringHomTensorCarrier A A σ Q) := Module.Free.of_basis (b.map e.symm)
  have hrange : ∀ z : ringHomTensorCarrier A A σ Q, E • z ∈ LinearMap.range φ := by
    intro z
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range φ)).mp
    exact htor (Submodule.Quotient.mk z)
  let gRange : ringHomTensorCarrier A A σ Q →ₗ[A] LinearMap.range φ :=
    (E • (LinearMap.id : ringHomTensorCarrier A A σ Q →ₗ[A]
      ringHomTensorCarrier A A σ Q)).codRestrict (LinearMap.range φ) hrange
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property φ.rangeRestrict gRange
    φ.surjective_rangeRestrict
  have hφψ : ∀ z, φ (ψ z) = E • z := by
    intro z
    exact congrArg Subtype.val (LinearMap.congr_fun hψ z)
  let f : Q →ₗ[A] Q := e.toLinearMap.comp φ
  let g : Q →ₗ[A] Q := ψ.comp e.symm.toLinearMap
  have hfg : f.comp g = E • (LinearMap.id : Q →ₗ[A] Q) := by
    ext q
    change e (φ (ψ (e.symm q))) = E • q
    rw [hφψ, map_smul, LinearEquiv.apply_symm_apply]
  have hdet : f.det * g.det = E ^ Module.finrank A Q := by
    rw [← LinearMap.det_comp, hfg, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hfdet : f.det ≠ 0 := by
    intro hf
    rw [hf, zero_mul] at hdet
    exact (pow_ne_zero _ hE) hdet.symm
  have hfker : LinearMap.ker f = ⊥ := by
    by_contra h
    exact hfdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp hfker
  have hinj : Function.Injective φ := by
    intro x y h
    apply hfinj
    exact congrArg e h
  have hψφ : ∀ q, ψ (φ q) = E • q := by
    intro q
    apply hinj
    exact (hφψ (φ q)).trans (φ.map_smul E q).symm
  refine ⟨hinj, ψ, ⟨LinearMap.ext hφψ, LinearMap.ext hψφ⟩, ?_⟩
  intro ψ' hψ'
  apply LinearMap.ext
  intro z
  apply hinj
  exact (LinearMap.congr_fun hψ'.1 z).trans (hφψ z).symm

end VasiuICM
#print axioms VasiuICM.breuilCokernel_existsUnique_reversePair
