import RequestProject.Reuse.NormalTensorEnlargedHodge
import RequestProject.Reuse.NormalOriginalSourceTensorOperators

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J)


/-- Restriction to the actual enlarged submodule on the native tensor carrier. -/
def normalTensorEnlargedHodgeEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) ≃ₗ[B] LinearMap.range (idealNormalInclusion B J l t) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  exact (normalOriginalSourceBaseChange A B f l t P e).ofSubmodules _ _
    (normalTensorEnlargedHodge_native A B f I J l t P Q e hQ hIJ)

theorem normalTensorEnlargedHodgeEquiv_coe :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)),
      (normalTensorEnlargedHodgeEquiv A B f I J l t P Q e hQ hIJ q : (l → B) × (t → B)) =
        normalOriginalSourceBaseChange A B f l t P e (q : ringHomTensorCarrier A B f P) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro q
  rfl

variable (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))

/-- Actual divided Frobenius on image(tensor Q) plus J times the ambient tensor. -/
def normalTensorEnlargedDivided :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[τ] ringHomTensorCarrier A B f P := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  exact (normalOriginalSourceBaseChange A B f l t P e).symm.toLinearMap.comp
    ((idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t U)).comp
      (normalTensorEnlargedHodgeEquiv A B f I J l t P Q e hQ hIJ).toLinearMap)

include hQ hIJ in
theorem normalTensorEnlargedOperators_ideal_action
    (hθ : ∀ a : J, τ (a : B) = θB * δB a) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))),
      (q : ringHomTensorCarrier A B f P) = (a : B) • v →
      normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U q = δB a • normalOriginalSourceTensorFrobenius A B f l t P e τ θB U v := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro a v q hq
  have hscalar : normalTensorEnlargedHodgeEquiv A B f I J l t P Q e hQ hIJ q =
      idealNormalSubmoduleScalarElement B J l t a (normalOriginalSourceBaseChange A B f l t P e v) := by
    apply Subtype.ext
    rw [normalTensorEnlargedHodgeEquiv_coe A B f I J l t P Q e hQ hIJ q]
    change normalOriginalSourceBaseChange A B f l t P e (q : ringHomTensorCarrier A B f P) = (a : B) • (normalOriginalSourceBaseChange A B f l t P e v)
    rw [hq, map_smul]
  apply (normalOriginalSourceBaseChange A B f l t P e).injective
  simp only [normalTensorEnlargedDivided, normalOriginalSourceTensorFrobenius,
    LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, LinearEquiv.apply_symm_apply]
  rw [hscalar]
  exact idealNormalSubmoduleDivided_ideal_action B J τ δB θB l t hθ
    (finiteCoordinateAutomorphismReduction A B f l t U) a (normalOriginalSourceBaseChange A B f l t P e v)


include hQ hIJ in
theorem normalTensorEnlargedDivided_span
    (a0 : J) (ha0 : δB a0 = 1) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    Submodule.span B (Set.range (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U)) = ⊤ := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  let E := normalOriginalSourceBaseChange A B f l t P e
  let EQ := normalTensorEnlargedHodgeEquiv A B f I J l t P Q e hQ hIJ
  let DB := normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U
  let DN := idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t U)
  have hle : Submodule.span B (Set.range DN) ≤
      (Submodule.span B (Set.range DB)).comap E.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    change E.symm (DN q) ∈ Submodule.span B (Set.range DB)
    apply Submodule.subset_span
    refine ⟨EQ.symm q, ?_⟩
    simp only [DB, DN, EQ, E, normalTensorEnlargedDivided,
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
