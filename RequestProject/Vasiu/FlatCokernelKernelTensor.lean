import RequestProject.Vasiu.AugmentedCechUniversalCoefficients
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R C0 C1 : Type u} [CommRing R]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

/-- Only the middle/last terms of the image/cokernel row need be flat. -/
theorem ker_subtype_rTensor_injective_exact_of_flat_cokernel
    [Module.Flat R C1] (δ : C0 →ₗ[R] C1)
    [Module.Flat R (C1 ⧸ LinearMap.range δ)]
    (N : Type u) [AddCommGroup N] [Module R N] :
    Function.Injective ((LinearMap.ker δ).subtype.rTensor N) ∧
      Function.Exact ((LinearMap.ker δ).subtype.rTensor N) (δ.rTensor N) := by
  let P := LinearMap.range δ
  let K := LinearMap.ker δ
  letI : Module.Flat R P := flat_submodule_of_flat_quotient P
  have hex : Function.Exact K.subtype δ.rangeRestrict := by
    intro x
    exact (show δ.rangeRestrict x = 0 ↔ δ x = 0 from Subtype.ext_iff).trans
      (LinearMap.exact_subtype_ker_map δ x)
  have hKN : Function.Injective (K.subtype.rTensor N) :=
    (K.subtype.lTensor_inj_iff_rTensor_inj N).mp
      (LinearMap.lTensor_injective_of_exact_of_flat δ.rangeRestrict
        δ.surjective_rangeRestrict K.subtype K.subtype_injective hex N)
  have hPN : Function.Injective (P.subtype.rTensor N) :=
    (P.subtype.lTensor_inj_iff_rTensor_inj N).mp
      (LinearMap.lTensor_injective_of_exact_of_flat P.mkQ P.mkQ_surjective
        P.subtype P.subtype_injective (LinearMap.exact_subtype_mkQ P) N)
  have hrow := _root_.rTensor_exact N hex δ.surjective_rangeRestrict
  have hδ (x : C0 ⊗[R] N) :
      P.subtype.rTensor N (δ.rangeRestrict.rTensor N x) = δ.rTensor N x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => simp [ha,hb]
  refine ⟨hKN,?_⟩
  intro x
  constructor
  · intro hx
    have hx' : δ.rangeRestrict.rTensor N x = 0 :=
      hPN (by rw [hδ,hx,map_zero])
    exact (hrow x).mp hx'
  · rintro ⟨y,rfl⟩
    have hy := (hrow (K.subtype.rTensor N y)).mpr ⟨y,rfl⟩
    have hz := congrArg (P.subtype.rTensor N) hy
    simpa only [hδ,map_zero] using! hz

/-- The original kernel is flat when C0 is also flat. -/
theorem flat_kernel_of_flat_cokernel [Module.Flat R C0] [Module.Flat R C1]
    (δ : C0 →ₗ[R] C1) [Module.Flat R (C1 ⧸ LinearMap.range δ)] :
    Module.Flat R (LinearMap.ker δ) := by
  letI : Module.Flat R (LinearMap.range δ) :=
    flat_submodule_of_flat_quotient (LinearMap.range δ)
  letI : Module.Flat R (C0 ⧸ LinearMap.ker δ) :=
    Module.Flat.of_linearEquiv δ.quotKerEquivRange
  exact flat_submodule_of_flat_quotient (LinearMap.ker δ)

/-- Canonical map, defined without flatness hypotheses. -/
def kernelRTensorMap (δ : C0 →ₗ[R] C1)
    (N : Type u) [AddCommGroup N] [Module R N] :
    (LinearMap.ker δ) ⊗[R] N →ₗ[R] LinearMap.ker (δ.rTensor N) :=
  ((LinearMap.ker δ).subtype.rTensor N).codRestrict (LinearMap.ker (δ.rTensor N)) (by
    intro x
    change δ.rTensor N ((LinearMap.ker δ).subtype.rTensor N x) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change δ (a : C0) ⊗ₜ[R] b = 0
      have ha : δ (a : C0) = 0 := a.property
      rw [ha,TensorProduct.zero_tmul]
    | add a b ha hb => simp [ha,hb])

def kernelRTensorEquivOfFlatCokernel [Module.Flat R C1]
    (δ : C0 →ₗ[R] C1) [Module.Flat R (C1 ⧸ LinearMap.range δ)]
    (N : Type u) [AddCommGroup N] [Module R N] :
    (LinearMap.ker δ) ⊗[R] N ≃ₗ[R] LinearMap.ker (δ.rTensor N) :=
  LinearEquiv.ofBijective (kernelRTensorMap δ N) (by
    have h := ker_subtype_rTensor_injective_exact_of_flat_cokernel δ N
    constructor
    · intro a b hab
      exact h.1 (congrArg Subtype.val hab)
    · intro x
      obtain ⟨y,hy⟩ := (h.2 x.val).mp x.property
      exact ⟨y,Subtype.ext hy⟩)

@[simp] theorem kernelRTensorEquivOfFlatCokernel_coe [Module.Flat R C1]
    (δ : C0 →ₗ[R] C1) [Module.Flat R (C1 ⧸ LinearMap.range δ)]
    (N : Type u) [AddCommGroup N] [Module R N] (x : (LinearMap.ker δ) ⊗[R] N) :
    (kernelRTensorEquivOfFlatCokernel δ N x).val =
      (LinearMap.ker δ).subtype.rTensor N x := rfl

end VasiuICM
#print axioms VasiuICM.ker_subtype_rTensor_injective_exact_of_flat_cokernel
#print axioms VasiuICM.flat_kernel_of_flat_cokernel
#print axioms VasiuICM.kernelRTensorEquivOfFlatCokernel
