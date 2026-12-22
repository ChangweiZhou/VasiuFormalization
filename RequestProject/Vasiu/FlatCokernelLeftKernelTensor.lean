import RequestProject.Vasiu.FlatCokernelKernelTensor

noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R C0 C1 : Type u} [CommRing R]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

private theorem kernelTensor_comm_map (D : Type u) [CommRing D] [Algebra R D]
    (f : C0 →ₗ[R] C1) (x : D ⊗[R] C0) :
    TensorProduct.comm R D C1 (f.lTensor D x) =
      f.rTensor D (TensorProduct.comm R D C0 x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp [ha,hb]

/-- Bijectivity of the EXISTING native D-linear canonical tensor-kernel map. -/
theorem tensorKer_bijective_of_flat_cokernel [Module.Flat R C1]
    (δ : C0 →ₗ[R] C1) [Module.Flat R (C1 ⧸ LinearMap.range δ)]
    (D : Type u) [CommRing D] [Algebra R D] :
    Function.Bijective (LinearMap.tensorKer D D δ) := by
  let K := LinearMap.ker δ
  have hR := ker_subtype_rTensor_injective_exact_of_flat_cokernel δ D
  constructor
  · intro x y hxy
    have hv : K.subtype.lTensor D x = K.subtype.lTensor D y := by
      simpa only [LinearMap.tensorKer_coe] using! congrArg Subtype.val hxy
    have hh := congrArg (TensorProduct.comm R D C0) hv
    rw [kernelTensor_comm_map,kernelTensor_comm_map] at hh
    exact (TensorProduct.comm R D K).injective (hR.1 hh)
  · intro x
    have hx : δ.lTensor D x.val = 0 := x.property
    have hxR : δ.rTensor D (TensorProduct.comm R D C0 x.val) = 0 := by
      rw [← kernelTensor_comm_map,hx,map_zero]
    obtain ⟨y,hy⟩ := (hR.2 (TensorProduct.comm R D C0 x.val)).mp hxR
    refine ⟨(TensorProduct.comm R D K).symm y,Subtype.ext ?_⟩
    rw [LinearMap.tensorKer_coe]
    change K.subtype.lTensor D ((TensorProduct.comm R D K).symm y) = x.val
    apply (TensorProduct.comm R D C0).injective
    rw [kernelTensor_comm_map,LinearEquiv.apply_symm_apply,hy]

/-- The native canonical D-linear comparison, not an arbitrary linear iso. -/
def leftKernelTensorEquivOfFlatCokernel [Module.Flat R C1]
    (δ : C0 →ₗ[R] C1) [Module.Flat R (C1 ⧸ LinearMap.range δ)]
    (D : Type u) [CommRing D] [Algebra R D] :
    D ⊗[R] LinearMap.ker δ ≃ₗ[D] LinearMap.ker (δ.baseChange D) :=
  LinearEquiv.ofBijective (LinearMap.tensorKer D D δ)
    (tensorKer_bijective_of_flat_cokernel δ D)

@[simp] theorem leftKernelTensorEquivOfFlatCokernel_tmul [Module.Flat R C1]
    (δ : C0 →ₗ[R] C1) [Module.Flat R (C1 ⧸ LinearMap.range δ)]
    (D : Type u) [CommRing D] [Algebra R D]
    (d : D) (x : LinearMap.ker δ) :
    (leftKernelTensorEquivOfFlatCokernel δ D (d ⊗ₜ[R] x)).val =
      d ⊗ₜ[R] (x : C0) := rfl

@[simp] theorem leftKernelTensorEquivOfFlatCokernel_coe [Module.Flat R C1]
    (δ : C0 →ₗ[R] C1) [Module.Flat R (C1 ⧸ LinearMap.range δ)]
    (D : Type u) [CommRing D] [Algebra R D]
    (x : D ⊗[R] LinearMap.ker δ) :
    (leftKernelTensorEquivOfFlatCokernel δ D x).val =
      (LinearMap.ker δ).subtype.baseChange D x :=
  LinearMap.tensorKer_coe D D δ x

end VasiuICM
#print axioms VasiuICM.leftKernelTensorEquivOfFlatCokernel
