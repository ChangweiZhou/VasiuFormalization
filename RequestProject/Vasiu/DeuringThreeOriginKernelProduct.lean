import RequestProject.Vasiu.DeuringThreeOriginKernelQuotient
import RequestProject.Vasiu.IdempotentPairInterpolation

-- Mathlib Dec 2026: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-! The actual H-local kernel quotient is the product of its original
origin and negative-kernel evaluations. No reducedness assumption is used. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

def originKernelIdempotent : OriginKernelQuotient a b :=
  -originKernelBase a b b * originKernelV a b

theorem originKernelIdempotent_mul_self :
    originKernelIdempotent a b * originKernelIdempotent a b = originKernelIdempotent a b := by
  unfold originKernelIdempotent
  linear_combination originKernelBase a b b * originKernelV_relation a b

@[simp] theorem originKernelEvaluation_idempotent :
    originKernelEvaluation a b (originKernelIdempotent a b) = 0 := by
  simp [originKernelIdempotent]
@[simp] theorem negativeOriginKernelEvaluation_idempotent :
    negativeOriginKernelEvaluation a b (originKernelIdempotent a b) = 1 := by
  simp [originKernelIdempotent, source_b_ne_zero a b]

def originKernelPairEvaluation : OriginKernelQuotient a b →+* K × K :=
  (originKernelEvaluation a b).prod (negativeOriginKernelEvaluation a b)

def originKernelInterpolation : K × K →+* OriginKernelQuotient a b :=
  idempotentPairInterpolation (originKernelBase a b) (originKernelIdempotent a b)
    (originKernelIdempotent_mul_self a b)

theorem originKernelInterpolation_pair :
    (originKernelInterpolation a b).comp (originKernelPairEvaluation a b) =
      RingHom.id (OriginKernelQuotient a b) := by
  apply originKernelQuotient_ringHom_ext a b
  · intro r
    change originKernelInterpolation a b
      (originKernelEvaluation a b (originKernelBase a b r),
       negativeOriginKernelEvaluation a b (originKernelBase a b r)) = originKernelBase a b r
    rw [originKernelEvaluation_base, negativeOriginKernelEvaluation_base]
    exact idempotentPairInterpolation_diagonal _ _ _ r
  · change originKernelInterpolation a b
      (originKernelEvaluation a b (originKernelV a b),
       negativeOriginKernelEvaluation a b (originKernelV a b)) = originKernelV a b
    rw [originKernelEvaluation_V, negativeOriginKernelEvaluation_V]
    change originKernelBase a b 0 * (1 - originKernelIdempotent a b) +
      originKernelBase a b (-b⁻¹) * originKernelIdempotent a b = originKernelV a b
    rw [map_zero, zero_mul, zero_add, map_neg]
    unfold originKernelIdempotent
    calc
      _ = originKernelBase a b (b⁻¹ * b) * originKernelV a b := by rw [map_mul]; ring
      _ = _ := by rw [inv_mul_cancel₀ (source_b_ne_zero a b), map_one, one_mul]

theorem originKernelPair_interpolation :
    (originKernelPairEvaluation a b).comp (originKernelInterpolation a b) = RingHom.id (K × K) := by
  apply RingHom.ext
  intro z
  apply Prod.ext
  · change originKernelEvaluation a b
      (originKernelBase a b z.1 * (1 - originKernelIdempotent a b) +
       originKernelBase a b z.2 * originKernelIdempotent a b) = z.1
    simp
  · change negativeOriginKernelEvaluation a b
      (originKernelBase a b z.1 * (1 - originKernelIdempotent a b) +
       originKernelBase a b z.2 * originKernelIdempotent a b) = z.2
    simp

def originKernelProductRingEquiv : OriginKernelQuotient a b ≃+* K × K :=
  { originKernelPairEvaluation a b with
    invFun := originKernelInterpolation a b
    left_inv := fun r => DFunLike.congr_fun (originKernelInterpolation_pair a b) r
    right_inv := fun z => DFunLike.congr_fun (originKernelPair_interpolation a b) z }

@[simp] theorem originKernelProductRingEquiv_apply (r : OriginKernelQuotient a b) :
    originKernelProductRingEquiv a b r =
      (originKernelEvaluation a b r, negativeOriginKernelEvaluation a b r) := rfl

#print axioms originKernelProductRingEquiv
#print axioms originKernelProductRingEquiv_apply
end VasiuICM.DeuringThreeCandidate
