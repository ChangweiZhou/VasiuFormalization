import RequestProject.Vasiu.DeuringThreeLocalizedOriginReadback
import RequestProject.Vasiu.DeuringThreeTargetElliptic
import Mathlib.Tactic.FieldSimp

/-! The actual source point (0,-b), written in the Y-chart, belongs to H≠0
and maps to the actual target origin under the constructed local map. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


include a in
theorem source_b_ne_zero : b ≠ 0 :=
  isUnit_iff_ne_zero.mp (source_elliptic_units a b).1

theorem negativeKernel_yEquation :
    ((sourceCurve a b).map (RingHom.id K)).toProjective.Equation ![0, 1, -b⁻¹] := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [WeierstrassCurve.map, sourceCurve, WeierstrassCurve.Projective.fin3_def_ext,
    RingHom.id_apply, zero_pow (by decide : (3 : ℕ) ≠ 0),
    one_pow, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero]
  field_simp [source_b_ne_zero a b] <;> ring

def negativeKernelYEvaluation : YAffineRing (sourceCurve a b) →+* K :=
  negationYLift (sourceCurve a b) (RingHom.id K) 0 (-b⁻¹) (negativeKernel_yEquation a b)

@[simp] theorem negativeKernelYEvaluation_base (r : K) :
    negativeKernelYEvaluation a b ((algebraMap K (YAffineRing (sourceCurve a b)) : K →+* YAffineRing (sourceCurve a b)) r) = r :=
  negationYLift_base _ _ _ _ (negativeKernel_yEquation a b) r
@[simp] theorem negativeKernelYEvaluation_U :
    negativeKernelYEvaluation a b (affineU (sourceCurve a b)) = 0 :=
  negationYLift_U _ _ _ _ (negativeKernel_yEquation a b)
@[simp] theorem negativeKernelYEvaluation_V :
    negativeKernelYEvaluation a b (affineV (sourceCurve a b)) = -b⁻¹ :=
  negationYLift_V _ _ _ _ (negativeKernel_yEquation a b)

theorem originH_negativeKernel : originH a b 0 (-b⁻¹) = -1 := by
  unfold originH originG
  simp only [mul_zero, add_zero, zero_add]
  field_simp [source_b_ne_zero a b] <;> ring

@[simp] theorem negativeKernelYEvaluation_denominator :
    negativeKernelYEvaluation a b (originDenominator a b) = -1 := by
  rw [originDenominator, map_originH, negativeKernelYEvaluation_base,
    negativeKernelYEvaluation_base, negativeKernelYEvaluation_U,
    negativeKernelYEvaluation_V, originH_negativeKernel]

def negativeKernelEvaluation : LocalizedOrigin a b →+* K :=
  Localization.awayLift (negativeKernelYEvaluation a b) (originDenominator a b)
    (by rw [negativeKernelYEvaluation_denominator]; exact isUnit_one.neg)

@[simp] theorem negativeKernelEvaluation_map (r : YAffineRing (sourceCurve a b)) :
    negativeKernelEvaluation a b (originLocalizationMap a b r) =
      negativeKernelYEvaluation a b r := by
  unfold negativeKernelEvaluation originLocalizationMap
  exact IsLocalization.Away.lift_eq _ _ _

theorem negativeKernelEvaluation_target :
    (negativeKernelEvaluation a b).comp (localizedOriginMap a b).toRingHom =
      yOriginRingHom (targetCurve a b) := by
  have hU : negativeKernelEvaluation a b (originLocalizedU a b) = 0 := by
    change negativeKernelEvaluation a b
      (originLocalizationMap a b (affineU (sourceCurve a b))) = 0
    rw [negativeKernelEvaluation_map, negativeKernelYEvaluation_U]
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro r
      change negativeKernelEvaluation a b (localizedOriginMap a b
        ((algebraMap K (YAffineRing (targetCurve a b)) : K →+* YAffineRing (targetCurve a b)) r)) =
          yOriginRingHom (targetCurve a b) ((algebraMap K (YAffineRing (targetCurve a b)) : K →+* YAffineRing (targetCurve a b)) r)
      rw [(localizedOriginMap a b).commutes]
      change negativeKernelEvaluation a b (originLocalizationMap a b
        ((algebraMap K (YAffineRing (sourceCurve a b)) : K →+* YAffineRing (sourceCurve a b)) r)) = _
      rw [negativeKernelEvaluation_map, negativeKernelYEvaluation_base, yOriginRingHom_base]
    · change negativeKernelEvaluation a b (localizedOriginMap a b (affineU (targetCurve a b))) =
        yOriginRingHom (targetCurve a b) (affineU (targetCurve a b))
      rw [localizedOriginMap_U, yOriginRingHom_U]
      simp only [originOutputU, map_mul, hU, zero_mul]
  · change negativeKernelEvaluation a b (localizedOriginMap a b (affineV (targetCurve a b))) =
      yOriginRingHom (targetCurve a b) (affineV (targetCurve a b))
    rw [localizedOriginMap_V, yOriginRingHom_V]
    simp only [originOutputV, map_mul, map_pow, hU, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul]

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.negativeKernel_yEquation
#print axioms VasiuICM.DeuringThreeCandidate.negativeKernelYEvaluation_denominator
#print axioms VasiuICM.DeuringThreeCandidate.negativeKernelEvaluation_target
