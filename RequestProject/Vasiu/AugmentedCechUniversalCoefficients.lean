import RequestProject.Vasiu.AugmentedCechCoefficientExtension
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Tensor

/-! A flat first Cech cokernel makes the
augmented H0 assertion universal in coefficients. This quotient is NOT H1.
The only original exactness input is the literal scalar augmentation R→C0. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM

/-- A submodule of a flat module with flat quotient is flat. -/
theorem flat_submodule_of_flat_quotient
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Submodule R M) [Module.Flat R M] [Module.Flat R (M ⧸ P)] :
    Module.Flat R P := by
  apply Module.Flat.iff_rTensor_injective'.mpr
  intro I
  have hi (N : Type u) [AddCommGroup N] [Module R N] :
      Function.Injective (P.subtype.lTensor N) :=
    LinearMap.lTensor_injective_of_exact_of_flat P.mkQ P.mkQ_surjective
      P.subtype P.subtype_injective (LinearMap.exact_subtype_mkQ P) N
  have hcomm (z : I ⊗[R] P) :
      P.subtype.lTensor R (I.subtype.rTensor P z) =
        I.subtype.rTensor M (P.subtype.lTensor I z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => simp [ha,hb]
  intro x y hxy
  apply hi I
  apply Module.Flat.rTensor_preserves_injective_linearMap I.subtype I.subtype_injective
  rw [← hcomm, ← hcomm, hxy]

variable {R C0 C1 : Type u} [CommRing R]
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

/-- Literal augmentation exactness becomes universal when the first
cokernel is flat. No tensor/kernel equivalence is assumed. -/
theorem coefficientH0Exact_of_flat_cokernel
    [Module.Flat R C1]
    (c : C0) (δ : C0 →ₗ[R] C1)
    [Module.Flat R (C1 ⧸ LinearMap.range δ)]
    (α : R →ₗ[R] C0) (hαone : α 1 = c)
    (hαinj : Function.Injective α) (hαδ : Function.Exact α δ)
    (N : Type u) [AddCommGroup N] [Module R N] :
    CoefficientH0Exact c δ N := by
  let P := LinearMap.range δ
  letI : Module.Flat R P := flat_submodule_of_flat_quotient P
  have hex : Function.Exact α δ.rangeRestrict := by
    intro x
    exact (show δ.rangeRestrict x = 0 ↔ δ x = 0 from Subtype.ext_iff).trans (hαδ x)
  have hαN : Function.Injective (α.rTensor N) :=
    (α.lTensor_inj_iff_rTensor_inj N).mp
      (LinearMap.lTensor_injective_of_exact_of_flat δ.rangeRestrict
        δ.surjective_rangeRestrict α hαinj hex N)
  have hiN : Function.Injective (P.subtype.rTensor N) :=
    (P.subtype.lTensor_inj_iff_rTensor_inj N).mp
      (LinearMap.lTensor_injective_of_exact_of_flat P.mkQ P.mkQ_surjective
        P.subtype P.subtype_injective (LinearMap.exact_subtype_mkQ P) N)
  have hrow := _root_.rTensor_exact N hex δ.surjective_rangeRestrict
  have hδ (z : C0 ⊗[R] N) :
      P.subtype.rTensor N (δ.rangeRestrict.rTensor N z) = δ.rTensor N z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => simp [ha,hb]
  have har (r : R) : α r = r • c := by
    simpa only [smul_eq_mul,mul_one,hαone] using! α.map_smul r (1 : R)
  have ha (z : R ⊗[R] N) :
      α.rTensor N z = coefficientAugmentation (R := R) c N (TensorProduct.lid R N z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r n =>
      simp only [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,
        coefficientAugmentation,TensorProduct.mk_apply,har]
      exact TensorProduct.smul_tmul (R := R) r c n
    | add a b ha hb => simp [ha,hb,TensorProduct.tmul_add]
  constructor
  · intro x y hxy
    apply (TensorProduct.lid R N).symm.injective
    apply hαN
    simpa only [ha,LinearEquiv.apply_symm_apply] using! hxy
  · intro z
    constructor
    · intro hz
      have hz' : δ.rangeRestrict.rTensor N z = 0 := hiN (by rw [hδ,hz,map_zero])
      obtain ⟨w,hw⟩ := (hrow z).mp hz'
      exact ⟨TensorProduct.lid R N w,(ha w).symm.trans hw⟩
    · rintro ⟨n,rfl⟩
      have hw : δ.rangeRestrict.rTensor N (α.rTensor N
          ((TensorProduct.lid R N).symm n)) = 0 :=
        (hrow _).mpr ⟨_,rfl⟩
      have hz := congrArg (P.subtype.rTensor N) hw
      simpa only [hδ,ha,LinearEquiv.apply_symm_apply,map_zero] using! hz

/-- The original coefficient assertion at R itself suffices for the previous
criterion; tensor-unit readback supplies the literal scalar augmentation. -/
theorem coefficientH0Exact_universal_of_flat_cokernel
    [Module.Flat R C1] (c : C0) (δ : C0 →ₗ[R] C1)
    [Module.Flat R (C1 ⧸ LinearMap.range δ)]
    (hR : CoefficientH0Exact c δ R)
    (N : Type u) [AddCommGroup N] [Module R N] :
    CoefficientH0Exact c δ N := by
  let α : R →ₗ[R] C0 := (TensorProduct.rid R C0).toLinearMap.comp
    (coefficientAugmentation (R := R) c R)
  have hαone : α 1 = c := by
    simp [α,coefficientAugmentation]
  have hαinj : Function.Injective α :=
    (TensorProduct.rid R C0).injective.comp hR.1
  have hd (z : C0 ⊗[R] R) :
      δ (TensorProduct.rid R C0 z) = TensorProduct.rid R C1 (δ.rTensor R z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp [ha,hb]
  have hex : Function.Exact α δ := by
    intro x
    constructor
    · intro hx
      have hz : δ.rTensor R (x ⊗ₜ[R] (1 : R)) = 0 := by
        simp only [LinearMap.rTensor_tmul,hx,TensorProduct.zero_tmul]
      obtain ⟨r,hr⟩ := (hR.2 _).mp hz
      refine ⟨r,?_⟩
      have h := congrArg (TensorProduct.rid R C0) hr
      simpa only [α,LinearMap.comp_apply,LinearEquiv.coe_coe,
        TensorProduct.rid_tmul,one_smul] using h
    · rintro ⟨r,rfl⟩
      change δ (TensorProduct.rid R C0 (coefficientAugmentation (R := R) c R r)) = 0
      rw [hd]
      have hz := (hR.2 (coefficientAugmentation (R := R) c R r)).mpr ⟨r,rfl⟩
      rw [hz,map_zero]
  exact coefficientH0Exact_of_flat_cokernel c δ α hαone hαinj hex N

end VasiuICM
#print axioms VasiuICM.flat_submodule_of_flat_quotient
#print axioms VasiuICM.coefficientH0Exact_of_flat_cokernel

#print axioms VasiuICM.coefficientH0Exact_universal_of_flat_cokernel
