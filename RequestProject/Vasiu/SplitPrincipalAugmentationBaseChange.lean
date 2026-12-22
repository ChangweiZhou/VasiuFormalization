import RequestProject.Vasiu.PrincipalAugmentationDivisionRules
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel

/-! Arbitrary base change of the SAME split principal augmentation.
No flatness of the new coefficient ring is assumed: tensoring the actual
B-linear divided remainder gives an explicit left inverse to multiplication
by the pulled-back parameter. Native API: TensorProduct.map/map_tmul and
induction_on; Algebra.TensorProduct.lift/lift_tmul, tmul_mul_tmul and
algebraMap_apply (mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365).
This is new source-only work until the sole compiler lane checks it. -/
noncomputable section
open scoped TensorProduct
open nonZeroDivisors
namespace VasiuICM
variable {B C D : Type*} [CommRing B] [CommRing C] [CommRing D]
  [Algebra B C] [Algebra B D]

def baseChangedPrincipalAugmentation (σ : C →ₐ[B] B) : D ⊗[B] C →ₐ[D] D :=
  Algebra.TensorProduct.lift (AlgHom.id D D)
    ((IsScalarTower.toAlgHom B B D).comp σ) (fun _ _ => Commute.all _ _)

@[simp] theorem baseChangedPrincipalAugmentation_tmul
    (σ : C →ₐ[B] B) (d : D) (c : C) :
    baseChangedPrincipalAugmentation (D := D) σ (d ⊗ₜ[B] c) =
      d * algebraMap B D (σ c) := rfl

def baseChangedDividedRemainder (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    D ⊗[B] C →ₗ[B] D ⊗[B] C :=
  TensorProduct.map (LinearMap.id : D →ₗ[B] D)
    (principalAugmentationDividedRemainder σ ht hI)

@[simp] theorem baseChangedDividedRemainder_tmul (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (d : D) (c : C) :
    baseChangedDividedRemainder (D := D) σ ht hI (d ⊗ₜ[B] c) =
      d ⊗ₜ[B] principalAugmentationDividedRemainder σ ht hI c := rfl

 theorem baseChangedDividedRemainder_parameter_mul (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (q : D ⊗[B] C) :
    baseChangedDividedRemainder σ ht hI ((1 ⊗ₜ[B] t) * q) = q := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul d c =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      baseChangedDividedRemainder_tmul, principalAugmentationDividedRemainder_parameter_mul]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

 theorem baseChangedParameter_mem_nonZeroDivisors (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    (1 ⊗ₜ[B] t : D ⊗[B] C) ∈ nonZeroDivisors (D ⊗[B] C) := by
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro q hq
    have h := congrArg (baseChangedDividedRemainder (D := D) σ ht hI) hq
    simpa only [baseChangedDividedRemainder_parameter_mul, map_zero] using! h
  · intro q hq
    have h := congrArg (baseChangedDividedRemainder (D := D) σ ht hI)
      (show (1 ⊗ₜ[B] t : D ⊗[B] C) * q = 0 by simpa only [mul_comm] using! hq)
    simpa only [baseChangedDividedRemainder_parameter_mul, map_zero] using! h

 theorem baseChangedDividedRemainder_decomposition (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (q : D ⊗[B] C) :
    algebraMap D (D ⊗[B] C) (baseChangedPrincipalAugmentation σ q) +
      (1 ⊗ₜ[B] t) * baseChangedDividedRemainder σ ht hI q = q := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul d c =>
    have hbal : (d * algebraMap B D (σ c)) ⊗ₜ[B] (1 : C) =
        d ⊗ₜ[B] algebraMap B C (σ c) := by
      simpa only [Algebra.smul_def, mul_one, one_mul, mul_comm] using!
        (TensorProduct.smul_tmul (R := B) (σ c) d (1 : C))
    simp only [baseChangedPrincipalAugmentation_tmul,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, baseChangedDividedRemainder_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hbal, ← TensorProduct.tmul_add, principalAugmentationDividedRemainder_spec]
  | add x y hx hy =>
    simp only [map_add, mul_add]
    calc
      _ = (algebraMap D (D ⊗[B] C) (baseChangedPrincipalAugmentation σ x) +
        (1 ⊗ₜ[B] t) * baseChangedDividedRemainder σ ht hI x) +
        (algebraMap D (D ⊗[B] C) (baseChangedPrincipalAugmentation σ y) +
        (1 ⊗ₜ[B] t) * baseChangedDividedRemainder σ ht hI y) := by abel
      _ = x + y := by rw [hx, hy]

 theorem baseChangedPrincipalAugmentation_ker (σ : C →ₐ[B] B) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    RingHom.ker (baseChangedPrincipalAugmentation (D := D) σ).toRingHom =
      Ideal.span {(1 ⊗ₜ[B] t : D ⊗[B] C)} := by
  have ht0 : σ t = 0 := by
    change t ∈ RingHom.ker σ.toRingHom
    rw [hI]
    exact Ideal.mem_span_singleton_self t
  apply le_antisymm
  · intro q hq
    change baseChangedPrincipalAugmentation σ q = 0 at hq
    apply Ideal.mem_span_singleton.mpr
    refine ⟨baseChangedDividedRemainder σ ht hI q, ?_⟩
    simpa only [hq, map_zero, zero_add] using!
      (baseChangedDividedRemainder_decomposition σ ht hI q).symm
  · apply Ideal.span_le.mpr
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    change baseChangedPrincipalAugmentation σ (1 ⊗ₜ[B] t : D ⊗[B] C) = 0
    simp only [baseChangedPrincipalAugmentation_tmul, ht0, map_zero, mul_zero]
end VasiuICM
#print axioms VasiuICM.baseChangedParameter_mem_nonZeroDivisors
#print axioms VasiuICM.baseChangedPrincipalAugmentation_ker
