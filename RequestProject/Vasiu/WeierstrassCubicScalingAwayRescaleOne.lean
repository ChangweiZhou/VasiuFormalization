import RequestProject.Vasiu.WeierstrassCubicScalingAwayOne
import RequestProject.Vasiu.WeierstrassCubicScalingAwayRescaleCore

/-! # Composition of the actual localization map with denominator adjustment -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open HomogeneousLocalization

universe u
variable {A : Type u} [CommRing A]
variable (W V : WeierstrassCurve A)
variable (f : CoordinateRing W →+* CoordinateRing V)
variable (hf : ∀ n a, a ∈ degree W n → f a ∈ degree V n)

theorem scalingAwayMap_rescale_one
    (s : CoordinateRing W) (t : CoordinateRing V) (hst : f s = t)
    (hs : s ∈ degree W 1) (ht : t ∈ degree V 1)
    (g x : CoordinateRing V) (hg : g ∈ degree V 0) (hx : x = t * g)
    (hxm : x ∈ degree V 1) (a : CoordinateRing W) (ha : a ∈ degree W 1) :
    ((awayMap (degree V) hg hx).comp (scalingAwayMap W V f hf s t hst))
        (Away.mk (degree W) hs 1 a (by simpa using! ha)) =
      Away.mk (degree V) hxm 1 (f a * g)
        (by simpa using! (SetLike.mul_mem_graded (hf _ _ ha) hg)) :=
  ScalingAwayRescaleCore.comp_one (degree W) (degree V) s t
    (scalingAwayMap W V f hf s t hst) hs ht g x hg hx hxm a (f a) ha (hf _ _ ha)
    (scalingAwayMap_mk_one W V f hf s t hst hs ht a ha)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.scalingAwayMap_rescale_one
