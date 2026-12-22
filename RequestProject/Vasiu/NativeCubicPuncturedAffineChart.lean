import RequestProject.Vasiu.WeierstrassCubicAffinePointSections
import RequestProject.Vasiu.WeierstrassCubicIntegral
import RequestProject.Vasiu.GenericPointLiftToNonemptyOpen

/-! The original x coordinate is nonzero, so its actual localized affine
chart is nonempty and contains the native generic point. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W : WeierstrassCurve K)

theorem nativeAffineX_ne_zero : affineX W ≠ 0 := by
  simpa only [WeierstrassCurve.Affine.CoordinateRing.XClass, map_zero, sub_zero] using!
    (WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero (W' := W.toAffine) (0 : K))

theorem nativeAffineXLocalization_nontrivial :
    Nontrivial (Localization.Away (affineX W)) := by
  letI : IsDomain (AffineCoordinateRing W) :=
    inferInstanceAs (IsDomain W.toAffine.CoordinateRing)
  have hn : algebraMap (AffineCoordinateRing W) (FractionRing (AffineCoordinateRing W))
      (affineX W) ≠ 0 := by
    intro hz
    apply nativeAffineX_ne_zero W
    apply IsFractionRing.injective (AffineCoordinateRing W) (FractionRing (AffineCoordinateRing W))
    simpa only [map_zero] using! hz
  let f : Localization.Away (affineX W) →+* FractionRing (AffineCoordinateRing W) :=
    IsLocalization.Away.lift (affineX W)
      (g := algebraMap (AffineCoordinateRing W) (FractionRing (AffineCoordinateRing W)))
      (isUnit_iff_ne_zero.mpr hn)
  exact f.domain_nontrivial

def nativePuncturedAffineChart :
    Spec (CommRingCat.of (Localization.Away (affineX W))) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (algebraMap (AffineCoordinateRing W)
    (Localization.Away (affineX W)))) ≫ affineChartInclusion W

instance nativePuncturedAffineChart_isOpenImmersion :
    IsOpenImmersion (nativePuncturedAffineChart W) := by
  dsimp only [nativePuncturedAffineChart]
  infer_instance

theorem nativePuncturedAffineChart_nonempty :
    Nonempty (Spec (CommRingCat.of (Localization.Away (affineX W)))) := by
  letI := nativeAffineXLocalization_nontrivial W
  infer_instance

theorem nativeGenericPoint_mem_puncturedAffineChart :
    letI := projectiveScheme_isIntegral W
    _root_.genericPoint (projectiveScheme W) ∈ Set.range (nativePuncturedAffineChart W) := by
  letI := projectiveScheme_isIntegral W
  letI := nativePuncturedAffineChart_nonempty W
  exact RationalExtension.genericPoint_mem_openImmersion_range (nativePuncturedAffineChart W)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeAffineX_ne_zero
#print axioms VasiuICM.WeierstrassCubic.nativeAffineXLocalization_nontrivial
#print axioms VasiuICM.WeierstrassCubic.nativeGenericPoint_mem_puncturedAffineChart
