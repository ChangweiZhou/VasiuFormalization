import RequestProject.Vasiu.WeierstrassCubicAffineTensorBaseChange

/-! # The actual secant denominator is regular -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem secantDifference_isRegular : IsRegular (secantDifference W) := by
  have h := affineBaseChangeX_sub_isRegular W (AffineCoordinateRing W) (affineX W)
  have hn := (show IsUnit (-1 : SecantPairRing W) from isUnit_neg_one).isRegular.mul h
  simpa only [neg_one_mul, neg_sub, secantDifference] using! hn

theorem secant_localization_injective :
    Function.Injective (algebraMap (SecantPairRing W) (SecantRing W)) :=
  IsLocalization.injective (M := Submonoid.powers (secantDifference W)) _
    (Submonoid.powers_le.mpr (secantDifference_isRegular W).mem_nonZeroDivisors)

end VasiuICM.WeierstrassCubic
