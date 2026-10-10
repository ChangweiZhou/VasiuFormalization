import RequestProject.Vasiu.WeierstrassCubicScalingLocalization
import RequestProject.Vasiu.WeierstrassCubicScalingAwayRescaleCore

/-! # Coefficients after an actual homogeneous denominator adjustment -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open HomogeneousLocalization

universe u
variable {A : Type u} [CommRing A]
variable (W V : WeierstrassCurve A)
variable (f : CoordinateRing W →+* CoordinateRing V)
variable (hf : ∀ n a, a ∈ degree W n → f a ∈ degree V n)

theorem scalingAwayMap_rescale_fromZero
    (hbase : ∀ a : A, f (quotientMap W (MvPolynomial.C a)) =
      quotientMap V (MvPolynomial.C a))
    (s : CoordinateRing W) (t : CoordinateRing V) (hst : f s = t)
    (g x : CoordinateRing V) (hg : g ∈ degree V 0) (hx : x = t * g) (a : A) :
    ((awayMap (degree V) hg hx).comp (scalingAwayMap W V f hf s t hst))
        (fromZeroRingHom (degree W) (Submonoid.powers s) (degreeZeroEquiv W a)) =
      fromZeroRingHom (degree V) (Submonoid.powers x) (degreeZeroEquiv V a) :=
  ScalingAwayRescaleCore.comp_fromZero (degree W) (degree V) s t
    (scalingAwayMap W V f hf s t hst) g x hg hx
    (degreeZeroEquiv W a) (degreeZeroEquiv V a)
    (scalingAwayMap_fromZeroRingHom W V f hf hbase s t hst a)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.scalingAwayMap_rescale_fromZero
