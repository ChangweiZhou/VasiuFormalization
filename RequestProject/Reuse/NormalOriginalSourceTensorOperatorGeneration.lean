import RequestProject.Reuse.NormalOriginalSourceTensorOperators
import RequestProject.Reuse.NormalOriginalSourceTensorHodgeCompatibility
import RequestProject.Reuse.IdealNormalSubmoduleOperators

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)

variable (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))

include hQ hIJ hf

theorem normalOriginalSourceTensorDivided_span
    (a0 : J) (ha0 : δB a0 = 1) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    Submodule.span B (Set.range (normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U)) = ⊤ := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  let E := normalOriginalSourceBaseChange A B f l t P e
  let EQ := normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf
  let DB := normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U
  let DN := idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t U)
  have hle : Submodule.span B (Set.range DN) ≤
      (Submodule.span B (Set.range DB)).comap E.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    change E.symm (DN q) ∈ Submodule.span B (Set.range DB)
    apply Submodule.subset_span
    refine ⟨EQ.symm q, ?_⟩
    simp only [DB, DN, EQ, E, normalOriginalSourceTensorDivided,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have hgen : Submodule.span B (Set.range DN) = ⊤ :=
    idealNormalSubmoduleDivided_span B J τ δB l t a0 ha0 (finiteCoordinateAutomorphismReduction A B f l t U)
  apply top_unique
  intro v hv
  have he : E v ∈ Submodule.span B (Set.range DN) := by rw [hgen]; trivial
  have hm := hle he
  change E.symm (E v) ∈ Submodule.span B (Set.range DB) at hm
  simpa only [LinearEquiv.symm_apply_apply] using! hm

end VasiuICM
