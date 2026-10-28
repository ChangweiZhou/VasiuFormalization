import RequestProject.Vasiu.AugmentedCechCoefficientExtension
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Flatness of the first Cech cokernel from
literal quotient-coefficient H0 exactness. Q=C1/range δ is NOT H1: no d1
kernel is imposed, and no finiteness assertion is made. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R C0 C1 : Type u} [CommRing R]
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

/-- The ideal tensor criterion follows by actual quotient lifts.
Only C1 flatness is needed: right exactness handles the C0 row. -/
theorem augmentedCech_cokernel_flat [Module.Flat R C1]
    (c : C0) (δ : C0 →ₗ[R] C1) (hc : δ c = 0)
    (hquot : ∀ I : Ideal R, CoefficientH0Exact (R := R) c δ (R ⧸ I)) :
    Module.Flat R (C1 ⧸ LinearMap.range δ) := by
  let Q := C1 ⧸ LinearMap.range δ
  let π : C1 →ₗ[R] Q := (LinearMap.range δ).mkQ
  have hπ : Function.Surjective π := Submodule.mkQ_surjective _
  have hδπ : Function.Exact δ π := LinearMap.exact_map_mkQ_range δ
  apply Module.Flat.iff_lTensor_injective'.mpr
  intro I
  let i : I →ₗ[R] R := I.subtype
  let q : R →ₗ[R] R ⧸ I := I.mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hiq : Function.Exact i q := LinearMap.exact_subtype_mkQ I
  have hqi : q.comp i = 0 := hiq.linearMap_comp_eq_zero
  have hrowR : Function.Exact (δ.rTensor R) (π.rTensor R) :=
    _root_.rTensor_exact R hδπ hπ
  have hrowI : Function.Exact (δ.rTensor I) (π.rTensor I) :=
    _root_.rTensor_exact I hδπ hπ
  have hcoef : Function.Exact (i.lTensor C0) (q.lTensor C0) :=
    _root_.lTensor_exact C0 hiq hq
  have hi1 : Function.Injective (i.lTensor C1) :=
    Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,hz⟩ := LinearMap.rTensor_surjective I hπ x
  have hz0 : π.rTensor R (i.lTensor C1 z) = 0 := by
    rw [coefficientDifferential_naturality,hz]
    exact hx
  obtain ⟨y,hy⟩ := (hrowR (i.lTensor C1 z)).mp hz0
  have hycycle : δ.rTensor (R ⧸ I) (q.lTensor C0 y) = 0 := by
    rw [coefficientDifferential_naturality,hy,← LinearMap.comp_apply,← LinearMap.lTensor_comp]
    simp only [hqi,LinearMap.lTensor_zero,LinearMap.zero_apply]
  obtain ⟨b,hb⟩ := ((hquot I).2 (q.lTensor C0 y)).mp hycycle
  obtain ⟨a,ha⟩ := hq b
  have hyred : q.lTensor C0 (y - c ⊗ₜ[R] a) = 0 := by
    rw [map_sub,LinearMap.lTensor_tmul,ha]
    change q.lTensor C0 y - coefficientAugmentation (R := R) c (R ⧸ I) b = 0
    rw [hb,sub_self]
  obtain ⟨w,hw⟩ := (hcoef (y - c ⊗ₜ[R] a)).mp hyred
  have hwz : δ.rTensor I w = z := by
    apply hi1
    rw [← coefficientDifferential_naturality,hw,map_sub,hy,
      LinearMap.rTensor_tmul,hc,TensorProduct.zero_tmul,sub_zero]
  have hzker : π.rTensor I z = 0 := (hrowI z).mpr ⟨w,hwz⟩
  exact hz.symm.trans hzker

end VasiuICM
#print axioms VasiuICM.augmentedCech_cokernel_flat
