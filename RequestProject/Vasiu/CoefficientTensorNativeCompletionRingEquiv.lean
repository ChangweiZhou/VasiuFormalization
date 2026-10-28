import RequestProject.Vasiu.CoefficientCompletionExtendedIdeal
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.TensorProduct.Basic

/-! Canonical finite-algebra tensor/completion ring comparison. The target has its
native extended-ideal ring structure; no ring structure is transported to the
coefficient-module completion. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
variable (a : Ideal R)

def coefficientTensorNativeCompletionMap
    (x : AdicCompletion a R ⊗[R] B) :
    AdicCompletion (a.map (algebraMap R B)) B :=
  coefficientCompletionExtendedIdealEquiv R B a (AdicCompletion.ofTensorProduct a B x)

theorem coefficientTensorNativeCompletionMap_add
    (x y : AdicCompletion a R ⊗[R] B) :
    coefficientTensorNativeCompletionMap R B a (x+y) =
      coefficientTensorNativeCompletionMap R B a x +
        coefficientTensorNativeCompletionMap R B a y := by
  apply AdicCompletion.ext
  intro n
  simp only [coefficientTensorNativeCompletionMap, map_add,
    coefficientCompletionExtendedIdealEquiv_val, AdicCompletion.val_add_apply]

theorem coefficientTensorNativeCompletionMap_zero :
    coefficientTensorNativeCompletionMap R B a 0 = 0 := by
  apply AdicCompletion.ext
  intro n
  simp only [coefficientTensorNativeCompletionMap, map_zero,
    coefficientCompletionExtendedIdealEquiv_val, AdicCompletion.val_zero_apply]

theorem coefficientTensorNativeCompletionMap_tmul_coordinate
    (r : AdicCompletion a R) (b : B) (n : ℕ) (c : R)
    (hc : r.val n = Submodule.Quotient.mk c) :
    (coefficientTensorNativeCompletionMap R B a (r ⊗ₜ[R] b)).val n =
      Submodule.Quotient.mk (algebraMap R B c * b) := by
  rw [coefficientTensorNativeCompletionMap,
    coefficientCompletionExtendedIdealEquiv_val, AdicCompletion.ofTensorProduct_tmul,
    AdicCompletion.smul_eval, hc]
  change coefficientExtendedIdealQuotientEquiv R B a n
    (Submodule.Quotient.mk (c • b)) = _
  rw [coefficientExtendedIdealQuotientEquiv_mk]
  exact congrArg Submodule.Quotient.mk (Algebra.smul_def c b)

theorem coefficientTensorNativeCompletionMap_one :
    coefficientTensorNativeCompletionMap R B a 1 = 1 := by
  apply AdicCompletion.ext
  intro n
  change (coefficientTensorNativeCompletionMap R B a
    ((1 : AdicCompletion a R) ⊗ₜ[R] (1 : B))).val n = _
  rw [coefficientTensorNativeCompletionMap_tmul_coordinate R B a 1 1 n 1 rfl,
    map_one, one_mul]
  rfl

theorem coefficientTensorNativeCompletionMap_mul
    (x y : AdicCompletion a R ⊗[R] B) :
    coefficientTensorNativeCompletionMap R B a (x*y) =
      coefficientTensorNativeCompletionMap R B a x *
        coefficientTensorNativeCompletionMap R B a y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [zero_mul, coefficientTensorNativeCompletionMap_zero]
  | add x z hx hz =>
      rw [add_mul, coefficientTensorNativeCompletionMap_add, hx, hz,
        coefficientTensorNativeCompletionMap_add, add_mul]
  | tmul r b =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [mul_zero, coefficientTensorNativeCompletionMap_zero]
      | add y z hy hz =>
          rw [mul_add, coefficientTensorNativeCompletionMap_add, hy, hz,
            coefficientTensorNativeCompletionMap_add, mul_add]
      | tmul s c =>
          apply AdicCompletion.ext
          intro n
          obtain ⟨r₀,hr⟩ := Ideal.Quotient.mk_surjective (r.val n)
          obtain ⟨s₀,hs⟩ := Ideal.Quotient.mk_surjective (s.val n)
          have hrs : (r*s).val n = Submodule.Quotient.mk (r₀*s₀) := by
            rw [AdicCompletion.val_mul, ← hr, ← hs]
            rfl
          rw [Algebra.TensorProduct.tmul_mul_tmul,
            coefficientTensorNativeCompletionMap_tmul_coordinate R B a _ _ n _ hrs,
            AdicCompletion.val_mul,
            coefficientTensorNativeCompletionMap_tmul_coordinate R B a _ _ n _ hr.symm,
            coefficientTensorNativeCompletionMap_tmul_coordinate R B a _ _ n _ hs.symm]
          change Submodule.Quotient.mk (algebraMap R B (r₀*s₀) * (b*c)) =
            Submodule.Quotient.mk ((algebraMap R B r₀*b)*(algebraMap R B s₀*c))
          congr 1
          rw [map_mul]
          ac_rfl

def coefficientTensorNativeCompletionRingEquiv [IsNoetherianRing R]
    [Module.Finite R B] :
    AdicCompletion a R ⊗[R] B ≃+* AdicCompletion (a.map (algebraMap R B)) B where
  toEquiv := (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian a B).toEquiv.trans
    (coefficientCompletionExtendedIdealEquiv R B a)
  map_add' := coefficientTensorNativeCompletionMap_add R B a
  map_mul' := coefficientTensorNativeCompletionMap_mul R B a

@[simp] theorem coefficientTensorNativeCompletionRingEquiv_one_tmul
    [IsNoetherianRing R] [Module.Finite R B] (b : B) :
    coefficientTensorNativeCompletionRingEquiv R B a (1 ⊗ₜ[R] b) =
      AdicCompletion.of (a.map (algebraMap R B)) B b := by
  change coefficientCompletionExtendedIdealEquiv R B a
    (AdicCompletion.ofTensorProduct a B (1 ⊗ₜ[R] b)) = _
  rw [AdicCompletion.ofTensorProduct_tmul, one_smul,
    coefficientCompletionExtendedIdealEquiv_of]

end VasiuICM
#print axioms VasiuICM.coefficientTensorNativeCompletionRingEquiv
#print axioms VasiuICM.coefficientTensorNativeCompletionRingEquiv_one_tmul
