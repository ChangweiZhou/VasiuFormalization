import RequestProject.Vasiu.DeuringThreeMappedTargetEquation
import RequestProject.Vasiu.WeierstrassCubicNegationAlgebra
import RequestProject.Vasiu.WeierstrassCubicClearedCoverageAlgebra

/-! Actual target affine-coordinate algebra map into the source x-localization.
This is only the x-invertible chart; global extension and kernel are separate. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {R : Type u} [CommRing R] (a b : R)

abbrev LocalizedSource := Localization.Away (affineX (sourceCurve a b))

def sourceLocalizationMap : AffineCoordinateRing (sourceCurve a b) →+* LocalizedSource a b :=
  algebraMap _ _

def localizedBase : R →+* LocalizedSource a b :=
  (sourceLocalizationMap a b).comp (algebraMap R (AffineCoordinateRing (sourceCurve a b)))

instance localizedAlgebra : Algebra R (LocalizedSource a b) := (localizedBase a b).toAlgebra

def localizedX : LocalizedSource a b := sourceLocalizationMap a b (affineX (sourceCurve a b))
def localizedY : LocalizedSource a b := sourceLocalizationMap a b (affineY (sourceCurve a b))
def localizedInvX : LocalizedSource a b :=
  IsLocalization.Away.invSelf (S := LocalizedSource a b) (affineX (sourceCurve a b))

theorem localizedX_mul_inv : localizedX a b * localizedInvX a b = 1 :=
  IsLocalization.Away.mul_invSelf (S := LocalizedSource a b) _

def outputX : LocalizedSource a b :=
  xNumerator (localizedBase a b a) (localizedBase a b b) (localizedX a b) * localizedInvX a b ^ 2

def outputY : LocalizedSource a b :=
  yNumerator (localizedBase a b a) (localizedBase a b b) (localizedX a b) (localizedY a b) *
    localizedInvX a b ^ 3

theorem localized_source_equation :
    localizedY a b ^ 2 + localizedBase a b a * localizedX a b * localizedY a b +
      localizedBase a b b * localizedY a b = localizedX a b ^ 3 := by
  have h := affineCoordinateRing_equation_map (sourceCurve a b) (sourceLocalizationMap a b)
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simpa [WeierstrassCurve.map, sourceCurve, localizedBase, localizedX, localizedY] using! h

theorem localized_target_equation :
    ((targetCurve a b).map (localizedBase a b)).toAffine.Equation (outputX a b) (outputY a b) := by
  have h := laurent_target_equation (localizedBase a b a) (localizedBase a b b)
    (localizedX a b) (localizedY a b) (localizedInvX a b)
    (localizedX_mul_inv a b) (localized_source_equation a b)
  change outputY a b ^ 2 + localizedBase a b a * outputX a b * outputY a b +
      localizedBase a b b * outputY a b =
    outputX a b ^ 3 - 5 * localizedBase a b a * localizedBase a b b * outputX a b -
      localizedBase a b a ^ 3 * localizedBase a b b - 7 * localizedBase a b b ^ 2 at h
  exact mapped_target_equation_of_coordinates (localizedBase a b) a b
    (outputX a b) (outputY a b) h

/-- The independently defined target curve maps contravariantly into the
actual localization of the source affine coordinate ring. -/
def localizedAffineMap : AffineCoordinateRing (targetCurve a b) →ₐ[R] LocalizedSource a b where
  __ := negationAffineLift (targetCurve a b) (localizedBase a b)
    (outputX a b) (outputY a b) (localized_target_equation a b)
  commutes' r := negationAffineLift_base (targetCurve a b) (localizedBase a b)
    (outputX a b) (outputY a b) (localized_target_equation a b) r

@[simp] theorem localizedAffineMap_X :
    localizedAffineMap a b (affineX (targetCurve a b)) = outputX a b :=
  negationAffineLift_X _ _ _ _ (localized_target_equation a b)
@[simp] theorem localizedAffineMap_Y :
    localizedAffineMap a b (affineY (targetCurve a b)) = outputY a b :=
  negationAffineLift_Y _ _ _ _ (localized_target_equation a b)

#print axioms localized_target_equation
#print axioms localizedAffineMap
#print axioms localizedAffineMap_X
#print axioms localizedAffineMap_Y
end VasiuICM.DeuringThreeCandidate
