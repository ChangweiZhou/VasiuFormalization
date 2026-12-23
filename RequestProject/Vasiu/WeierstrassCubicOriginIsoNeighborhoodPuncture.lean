import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodParameter
import RequestProject.Vasiu.WeierstrassCubicOriginPoleLocalization

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-! # The actual isomorphism on a localized punctured origin neighbourhood

The derived unit comparison makes the target parameter invertible on the
source puncture. The localization lift below therefore extends the actual
local ring map to the target's punctured parameter chart.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

theorem originNeighborhoodPuncture_parameter_isUnit (s : OriginParameterRing W) :
    IsUnit (originNeighborhoodPuncture W s (originNeighborhoodParameter W s)) := by
  rw [originNeighborhoodParameter, originNeighborhoodPuncture_map]
  exact (IsLocalization.Away.algebraMap_isUnit (originParameterU W)).map
    (originPuncturedNeighborhoodMap W s)

/-- Extend the actual local ring map by inverting the target parameter. -/
def originIsoPuncturedMap (s : OriginParameterRing W)
    (f : OriginParameterRing W' →+* OriginNeighborhoodRing W s)
    (a : (OriginNeighborhoodRing W s)ˣ)
    (ha : f (originParameterU W') = originNeighborhoodParameter W s * a) :
    PuncturedOriginRing W' →+* OriginPuncturedNeighborhoodRing W s :=
  IsLocalization.Away.lift (originParameterU W')
    (show IsUnit (((originNeighborhoodPuncture W s).comp f) (originParameterU W')) from by
      change IsUnit (originNeighborhoodPuncture W s (f (originParameterU W')))
      rw [ha, map_mul]
      exact (originNeighborhoodPuncture_parameter_isUnit W s).mul
        (a.isUnit.map (originNeighborhoodPuncture W s)))

@[simp] theorem originIsoPuncturedMap_map (s : OriginParameterRing W)
    (f : OriginParameterRing W' →+* OriginNeighborhoodRing W s)
    (a : (OriginNeighborhoodRing W s)ˣ)
    (ha : f (originParameterU W') = originNeighborhoodParameter W s * a)
    (r : OriginParameterRing W') :
    originIsoPuncturedMap W W' s f a ha (puncturedOriginMap W' r) =
      originNeighborhoodPuncture W s (f r) :=
  IsLocalization.Away.lift_eq _ _ _

theorem originIsoPuncturedMap_comp (s : OriginParameterRing W)
    (f : OriginParameterRing W' →+* OriginNeighborhoodRing W s)
    (a : (OriginNeighborhoodRing W s)ˣ)
    (ha : f (originParameterU W') = originNeighborhoodParameter W s * a) :
    (originIsoPuncturedMap W W' s f a ha).comp (puncturedOriginMap W') =
      (originNeighborhoodPuncture W s).comp f :=
  RingHom.ext (originIsoPuncturedMap_map W W' s f a ha)

-- Mathlib v4.34: these `Spec.map` rewrites take longer to elaborate.
set_option maxHeartbeats 1000000 in
@[reassoc] theorem originIsoPuncturedMap_spec_parameter (s : OriginParameterRing W)
    (f : OriginParameterRing W' →+* OriginNeighborhoodRing W s)
    (a : (OriginNeighborhoodRing W s)ˣ)
    (ha : f (originParameterU W') = originNeighborhoodParameter W s * a) :
    Spec.map (CommRingCat.ofHom (originIsoPuncturedMap W W' s f a ha)) ≫
        Spec.map (CommRingCat.ofHom (puncturedOriginMap W')) =
      Spec.map (CommRingCat.ofHom (originNeighborhoodPuncture W s)) ≫
        Spec.map (CommRingCat.ofHom f) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((originIsoPuncturedMap W W' s f a ha).comp (puncturedOriginMap W'))) =
    Spec.map (CommRingCat.ofHom ((originNeighborhoodPuncture W s).comp f))
  rw [originIsoPuncturedMap_comp]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.originIsoPuncturedMap_comp
#print axioms VasiuICM.WeierstrassCubic.originIsoPuncturedMap_spec_parameter
