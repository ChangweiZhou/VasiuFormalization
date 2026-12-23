import RequestProject.Vasiu.DeuringThreeOriginTargetEquation
import RequestProject.Vasiu.WeierstrassCubicNegationAlgebra
import RequestProject.Vasiu.WeierstrassCubicInputInfinityChart

/-! Actual target Y-chart algebra map on the explicit source neighborhood H≠0.
The denominator takes value one at the origin; global extension remains separate. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart
variable {R : Type u} [CommRing R] (a b : R)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


def originDenominator : YAffineRing (sourceCurve a b) :=
  originH ((algebraMap R (YAffineRing (sourceCurve a b)) : R →+* YAffineRing (sourceCurve a b)) a) ((algebraMap R (YAffineRing (sourceCurve a b)) : R →+* YAffineRing (sourceCurve a b)) b)
    (affineU (sourceCurve a b)) (affineV (sourceCurve a b))
abbrev LocalizedOrigin := Localization.Away (originDenominator a b)
def originLocalizationMap : YAffineRing (sourceCurve a b) →+* LocalizedOrigin a b := algebraMap _ _
def originLocalizedBase : R →+* LocalizedOrigin a b :=
  (originLocalizationMap a b).comp ((algebraMap R (YAffineRing (sourceCurve a b)) : R →+* YAffineRing (sourceCurve a b)))
instance originLocalizedAlgebra : Algebra R (LocalizedOrigin a b) := (originLocalizedBase a b).toAlgebra

def originLocalizedU : LocalizedOrigin a b := originLocalizationMap a b (affineU (sourceCurve a b))
def originLocalizedV : LocalizedOrigin a b := originLocalizationMap a b (affineV (sourceCurve a b))
def originInvH : LocalizedOrigin a b :=
  IsLocalization.Away.invSelf (S := LocalizedOrigin a b) (originDenominator a b)

theorem originLocalized_inverse :
    originH (originLocalizedBase a b a) (originLocalizedBase a b b)
      (originLocalizedU a b) (originLocalizedV a b) * originInvH a b = 1 := by
  have hh : originLocalizationMap a b (originDenominator a b) =
      originH (originLocalizedBase a b a) (originLocalizedBase a b b)
        (originLocalizedU a b) (originLocalizedV a b) := by
    exact map_originH (originLocalizationMap a b)
      ((algebraMap R (YAffineRing (sourceCurve a b)) : R →+* YAffineRing (sourceCurve a b)) a)
      ((algebraMap R (YAffineRing (sourceCurve a b)) : R →+* YAffineRing (sourceCurve a b)) b)
      (affineU (sourceCurve a b)) (affineV (sourceCurve a b))
  rw [← hh]
  exact IsLocalization.Away.mul_invSelf (S := LocalizedOrigin a b) _

theorem originLocalized_source_equation :
    originLocalizedV a b * originG (originLocalizedBase a b a) (originLocalizedBase a b b)
      (originLocalizedU a b) (originLocalizedV a b) = originLocalizedU a b ^ 3 := by
  have h := yCoordinateRing_equation_map (sourceCurve a b) (originLocalizationMap a b)
  rw [WeierstrassCurve.Projective.equation_iff] at h
  simp only [WeierstrassCurve.map, sourceCurve, WeierstrassCurve.Projective.fin3_def_ext,
    map_zero, one_pow, one_mul, mul_one, zero_mul, add_zero] at h
  change originLocalizedV a b + originLocalizedBase a b a * originLocalizedU a b *
      originLocalizedV a b + originLocalizedBase a b b * originLocalizedV a b ^ 2 -
      originLocalizedU a b ^ 3 = 0 at h
  unfold originG
  linear_combination h

def originOutputU : LocalizedOrigin a b :=
  originLocalizedU a b * originL (originLocalizedBase a b a) (originLocalizedBase a b b)
    (originLocalizedU a b) (originLocalizedV a b) * originInvH a b

def originOutputV : LocalizedOrigin a b := originLocalizedU a b ^ 3 * originInvH a b

theorem originLocalized_target_equation :
    ((targetCurve a b).map (originLocalizedBase a b)).toProjective.Equation
      ![originOutputU a b, 1, originOutputV a b] := by
  rw [targetCurve_map]
  exact origin_target_equation (originLocalizedBase a b a) (originLocalizedBase a b b)
    (originLocalizedU a b) (originLocalizedV a b) (originInvH a b)
    (originLocalized_source_equation a b) (originLocalized_inverse a b)

def localizedOriginMap : YAffineRing (targetCurve a b) →ₐ[R] LocalizedOrigin a b where
  __ := negationYLift (targetCurve a b) (originLocalizedBase a b)
    (originOutputU a b) (originOutputV a b) (originLocalized_target_equation a b)
  commutes' r := negationYLift_base (targetCurve a b) (originLocalizedBase a b)
    (originOutputU a b) (originOutputV a b) (originLocalized_target_equation a b) r

@[simp] theorem localizedOriginMap_U :
    localizedOriginMap a b (affineU (targetCurve a b)) = originOutputU a b :=
  negationYLift_U _ _ _ _ (originLocalized_target_equation a b)
@[simp] theorem localizedOriginMap_V :
    localizedOriginMap a b (affineV (targetCurve a b)) = originOutputV a b :=
  negationYLift_V _ _ _ _ (originLocalized_target_equation a b)

#print axioms originLocalized_target_equation
#print axioms localizedOriginMap
#print axioms localizedOriginMap_U
#print axioms localizedOriginMap_V
end VasiuICM.DeuringThreeCandidate
