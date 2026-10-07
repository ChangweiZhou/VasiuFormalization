import RequestProject.Vasiu.WeierstrassCubicChartCoefficientMaps
import RequestProject.Vasiu.StandardModularUniversalYChartInverse

/-!
# Coefficient pushouts on the actual homogeneous chart rings

The proved affine equation pushouts transport through the explicit chart ring
isomorphisms. The compatibility conditions are the already proved base and
dehomogenization formulas. No global cartesian square is assumed or asserted.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace VasiuICM.WeierstrassCubic

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

/-- The actual degree-zero Z-localization square is a coefficient pushout. -/
theorem zChartCoefficient_isPushout :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (zChartBaseMap W))
      (CommRingCat.ofHom (zChartBaseMap (W.map f)))
      (CommRingCat.ofHom (zChartCoefficientMap W f)) := by
  refine (affineCoefficient_isPushout W f).of_iso'
    (Iso.refl _) (Iso.refl _) (zChartRingEquiv W).toCommRingCatIso
    (zChartRingEquiv (W.map f)).toCommRingCatIso ?_ ?_ ?_ ?_
  · simp
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (chartToAffine_base W a).symm
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact (chartToAffine_base (W.map f) b).symm
  · apply CommRingCat.hom_ext
    exact (zChartCoefficientMap_toAffine W f).symm

end VasiuICM.WeierstrassCubic

namespace VasiuICM.WeierstrassCubicYChart

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

/-- The actual degree-zero Y-localization square is a coefficient pushout. -/
theorem yChartCoefficient_isPushout :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (yChartBaseMap W))
      (CommRingCat.ofHom (yChartBaseMap (W.map f)))
      (CommRingCat.ofHom (yChartCoefficientMap W f)) := by
  refine (yAffineCoefficient_isPushout W f).of_iso'
    (Iso.refl _) (Iso.refl _) (yChartRingEquiv W).toCommRingCatIso
    (yChartRingEquiv (W.map f)).toCommRingCatIso ?_ ?_ ?_ ?_
  · simp
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (yChartToAffine_base W a).symm
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact (yChartToAffine_base (W.map f) b).symm
  · apply CommRingCat.hom_ext
    exact (yChartCoefficientMap_toAffine W f).symm

end VasiuICM.WeierstrassCubicYChart

#print axioms VasiuICM.WeierstrassCubic.zChartCoefficient_isPushout
#print axioms VasiuICM.WeierstrassCubicYChart.yChartCoefficient_isPushout
