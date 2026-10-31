import RequestProject.Vasiu.NativeCubicTraceOriginNeighborhood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Explicit origin regularization of the actual finite trace. Its inputs A,B
are the regular nonzero-translate remainder sums on the PRODUCED original
origin neighbourhood. This module does not assume a target equation or group
law. Generic matching uses original x*u²=D and y*u³=D identities. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic

section Algebra
variable {R K : Type u} [CommRing R] [CommRing K]
  (ε : R →+* K) (u D A B q : R)

def traceOriginDenominator : R := D + u^3 * B
abbrev TraceOriginLocalized := Localization.Away (traceOriginDenominator u D B)
def traceOriginLocalizationMap : R →+* TraceOriginLocalized u D B := algebraMap _ _
def traceOriginInverse : TraceOriginLocalized u D B :=
  IsLocalization.Away.invSelf (traceOriginDenominator u D B)

def traceOriginOutputU : TraceOriginLocalized u D B :=
  traceOriginLocalizationMap u D B (q * u * (D + u^2 * A)) * traceOriginInverse u D B

def traceOriginOutputV : TraceOriginLocalized u D B :=
  traceOriginLocalizationMap u D B (q^3 * u^3) * traceOriginInverse u D B

theorem traceOriginDenominator_evaluation (hu : ε u = 0) (hD : ε D = 1) :
    ε (traceOriginDenominator u D B) = 1 := by
  simp only [traceOriginDenominator, map_add, map_mul, map_pow, hu, hD,
    zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul, add_zero]

def traceOriginLocalizedEvaluation (hu : ε u = 0) (hD : ε D = 1) :
    TraceOriginLocalized u D B →+* K :=
  Localization.awayLift ε (traceOriginDenominator u D B)
    (by rw [traceOriginDenominator_evaluation ε u D B hu hD]; exact isUnit_one)

@[simp] theorem traceOriginLocalizedEvaluation_map (hu : ε u = 0) (hD : ε D = 1)
    (r : R) : traceOriginLocalizedEvaluation ε u D B hu hD
      (traceOriginLocalizationMap u D B r) = ε r :=
  IsLocalization.Away.lift_eq (traceOriginDenominator u D B)
    (by rw [traceOriginDenominator_evaluation ε u D B hu hD]; exact isUnit_one) r

theorem traceOriginOutput_at_origin (hu : ε u = 0) (hD : ε D = 1) :
    traceOriginLocalizedEvaluation ε u D B hu hD (traceOriginOutputU u D A B q) = 0 ∧
    traceOriginLocalizedEvaluation ε u D B hu hD (traceOriginOutputV u D B q) = 0 := by
  constructor
  · simp only [traceOriginOutputU, map_mul, traceOriginLocalizedEvaluation_map,
      map_add, map_mul, map_pow, hu, mul_zero, zero_mul]
  · simp only [traceOriginOutputV, map_mul, traceOriginLocalizedEvaluation_map,
      map_pow, hu, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_mul]
end Algebra

section Original
variable {K : Type u} [Field K] (W : WeierstrassCurve K)
  (s : OriginParameterRing W) (hs : IsUnit (originParameterAugmentation W s))

def traceOriginNeighborhoodU : OriginNeighborhoodRing W s :=
  algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s) (originParameterU W)
def traceOriginNeighborhoodD : OriginNeighborhoodRing W s :=
  algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s) (originParameterD W)

theorem traceOriginNeighborhoodU_evaluation :
    originNeighborhoodAugmentation W s hs (traceOriginNeighborhoodU W s) = 0 := by
  rw [traceOriginNeighborhoodU, originNeighborhoodAugmentation_map,
    originParameterAugmentation_U]
theorem traceOriginNeighborhoodD_evaluation :
    originNeighborhoodAugmentation W s hs (traceOriginNeighborhoodD W s) = 1 := by
  rw [traceOriginNeighborhoodD, originNeighborhoodAugmentation_map,
    originParameterAugmentation_D]

/-- The actual second denominator is a unit at the entire original origin. -/
theorem traceOriginNeighborhoodDenominator_evaluation
    (B : OriginNeighborhoodRing W s) :
    originNeighborhoodAugmentation W s hs
      (traceOriginDenominator (traceOriginNeighborhoodU W s)
        (traceOriginNeighborhoodD W s) B) = 1 :=
  traceOriginDenominator_evaluation (originNeighborhoodAugmentation W s hs)
    (traceOriginNeighborhoodU W s) (traceOriginNeighborhoodD W s) B
    (traceOriginNeighborhoodU_evaluation W s hs) (traceOriginNeighborhoodD_evaluation W s hs)
end Original

section GenericReadback
variable {F : Type u} [Field F]
/-- Generic Y-chart normalization identities with original strict leading
coefficients. The inverse hL is supplied by the ACTUAL localization at L. -/
theorem traceOrigin_generic_coordinates (u D A B d x y invL : F)
    (hd : d ≠ 0) (hx : x * u^2 = D) (hy : y * u^3 = D)
    (hL : (D + u^3 * B) * invL = 1) :
    (d⁻¹^2 * (x+A)) * (d^3 * u^3 * invL) =
      d * u * (D + u^2*A) * invL ∧
    (d⁻¹^3 * (y+B)) * (d^3 * u^3 * invL) = 1 := by
  constructor
  · rw [← hx]
    field_simp [hd]
    <;> ring
  · calc
      (d⁻¹^3 * (y+B)) * (d^3 * u^3 * invL) = (y*u^3 + u^3*B)*invL := by
        field_simp [hd]
        <;> ring
      _ = 1 := by rw [hy]; exact hL
end GenericReadback

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.traceOriginOutput_at_origin
#print axioms VasiuICM.WeierstrassCubic.traceOriginNeighborhoodDenominator_evaluation
#print axioms VasiuICM.WeierstrassCubic.traceOrigin_generic_coordinates
