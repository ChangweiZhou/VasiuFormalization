import RequestProject.Vasiu.WeierstrassCubicScalingLocalization

/-! # The exponent-one formula for the actual homogeneous localization map -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open HomogeneousLocalization

universe u
variable {A : Type u} [CommRing A]
variable (W V : WeierstrassCurve A)
variable (f : CoordinateRing W →+* CoordinateRing V)
variable (hf : ∀ n a, a ∈ degree W n → f a ∈ degree V n)

theorem scalingAwayMap_mk_one (s : CoordinateRing W) (t : CoordinateRing V)
    (hst : f s = t) (hs : s ∈ degree W 1) (ht : t ∈ degree V 1)
    (a : CoordinateRing W) (ha : a ∈ degree W 1) :
    scalingAwayMap W V f hf s t hst
        (Away.mk (degree W) hs 1 a (by simpa using! ha)) =
      Away.mk (degree V) ht 1 (f a) (by simpa using! hf _ _ ha) := by
  trace "scalingAwayMap_mk_one: statement elaborated"
  have h := scalingAwayMap_mk W V f hf s t hst
    (1 • 1) ⟨a, by simpa using! ha⟩ 1 (SetLike.pow_mem_graded 1 hs)
  trace "scalingAwayMap_mk_one: accepted raw formula instantiated"
  exact h

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.scalingAwayMap_mk_one
