import RequestProject.Vasiu.WeierstrassCubicScalingAwayRescaleOne
import RequestProject.Vasiu.WeierstrassCubicScalingAwayRescaleCoefficient

/-!
# Direct formulas for the actual homogeneous chart map

These formulas use the accepted representative computations for
`scalingAwayMap`, followed by a degree-zero denominator adjustment.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.ScalingYChartMapDirectCore

open HomogeneousLocalization

universe u
variable {A : Type u} [CommRing A]
variable (W V : WeierstrassCurve A)
variable (e : CoordinateRing W ≃ₐ[A] CoordinateRing V)
variable (he : ∀ n a, a ∈ degree W n → e a ∈ degree V n)

theorem map_equiv_one (s : CoordinateRing W) (hs : s ∈ degree W 1)
    (a : CoordinateRing W) (ha : a ∈ degree W 1) :
    scalingAwayMap W V e.toRingEquiv.toRingHom he s (e s) rfl
        (Away.mk (degree W) hs 1 a (by simpa using! ha)) =
      Away.mk (degree V) (he _ _ hs) 1 (e a) (by simpa using! he _ _ ha) :=
  scalingAwayMap_mk_one W V e.toRingEquiv.toRingHom he
    s (e s) rfl hs (he _ _ hs) a ha

#print axioms map_equiv_one

theorem rescale_equiv_one (s : CoordinateRing W) (hs : s ∈ degree W 1)
    (g x : CoordinateRing V) (hg : g ∈ degree V 0) (hx : x = e s * g)
    (hxm : x ∈ degree V 1) (a : CoordinateRing W) (ha : a ∈ degree W 1) :
    ((awayMap (degree V) hg hx).comp
      (scalingAwayMap W V e.toRingEquiv.toRingHom he s (e s) rfl))
        (Away.mk (degree W) hs 1 a (by simpa using! ha)) =
      Away.mk (degree V) hxm 1 (e a * g)
        (by simpa using! (SetLike.mul_mem_graded (he _ _ ha) hg)) :=
  scalingAwayMap_rescale_one W V e.toRingEquiv.toRingHom he
    s (e s) rfl hs (he _ _ hs) g x hg hx hxm a ha

#print axioms rescale_equiv_one

theorem rescale_equiv_fromZero
    (hbase : ∀ a : A, e (quotientMap W (MvPolynomial.C a)) =
      quotientMap V (MvPolynomial.C a))
    (s : CoordinateRing W) (g x : CoordinateRing V)
    (hg : g ∈ degree V 0) (hx : x = e s * g) (a : A) :
    ((awayMap (degree V) hg hx).comp
      (scalingAwayMap W V e.toRingEquiv.toRingHom he s (e s) rfl))
        (fromZeroRingHom (degree W) (Submonoid.powers s) (degreeZeroEquiv W a)) =
      fromZeroRingHom (degree V) (Submonoid.powers x) (degreeZeroEquiv V a) :=
  scalingAwayMap_rescale_fromZero W V e.toRingEquiv.toRingHom he hbase
    s (e s) rfl g x hg hx a

#print axioms rescale_equiv_fromZero

end VasiuICM.WeierstrassCubic.ScalingYChartMapDirectCore
