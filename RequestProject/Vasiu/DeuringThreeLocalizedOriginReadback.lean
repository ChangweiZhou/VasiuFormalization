import RequestProject.Vasiu.DeuringThreeLocalizedOriginMap
import RequestProject.Vasiu.WeierstrassCubicBothInfinityChart

/-! Actual origin evaluation on the constructed local chart. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart AlgebraicGeometry CategoryTheory
variable {R : Type u} [CommRing R] (a b : R)

@[simp] theorem originDenominator_at_origin :
    yOriginRingHom (sourceCurve a b) (originDenominator a b) = 1 := by
  rw [originDenominator, map_originH, yOriginRingHom_base, yOriginRingHom_base,
    yOriginRingHom_U, yOriginRingHom_V, originH_zero]

def originEvaluation : LocalizedOrigin a b →+* R :=
  Localization.awayLift (yOriginRingHom (sourceCurve a b)) (originDenominator a b)
    (by rw [originDenominator_at_origin]; exact isUnit_one)

@[simp] theorem originEvaluation_map (r : YAffineRing (sourceCurve a b)) :
    originEvaluation a b (originLocalizationMap a b r) = yOriginRingHom (sourceCurve a b) r := by
  unfold originEvaluation originLocalizationMap
  exact IsLocalization.Away.lift_eq _ _ _

theorem originEvaluation_target :
    (originEvaluation a b).comp (localizedOriginMap a b).toRingHom = yOriginRingHom (targetCurve a b) := by
  have hU : originEvaluation a b (originLocalizedU a b) = 0 := by
    change originEvaluation a b (originLocalizationMap a b (affineU (sourceCurve a b))) = 0
    rw [originEvaluation_map, yOriginRingHom_U]
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro r
      change originEvaluation a b (localizedOriginMap a b
        ((algebraMap R (YAffineRing (targetCurve a b)) : R →+* YAffineRing (targetCurve a b)) r)) =
          yOriginRingHom (targetCurve a b) ((algebraMap R (YAffineRing (targetCurve a b)) : R →+* YAffineRing (targetCurve a b)) r)
      rw [(localizedOriginMap a b).commutes]
      change originEvaluation a b (originLocalizationMap a b
        ((algebraMap R (YAffineRing (sourceCurve a b)) : R →+* YAffineRing (sourceCurve a b)) r)) =
          yOriginRingHom (targetCurve a b) ((algebraMap R (YAffineRing (targetCurve a b)) : R →+* YAffineRing (targetCurve a b)) r)
      rw [originEvaluation_map, yOriginRingHom_base, yOriginRingHom_base]
    · change originEvaluation a b (localizedOriginMap a b (affineU (targetCurve a b))) =
        yOriginRingHom (targetCurve a b) (affineU (targetCurve a b))
      rw [localizedOriginMap_U, yOriginRingHom_U]
      simp only [originOutputU, map_mul, hU, zero_mul]
  · change originEvaluation a b (localizedOriginMap a b (affineV (targetCurve a b))) =
      yOriginRingHom (targetCurve a b) (affineV (targetCurve a b))
    rw [localizedOriginMap_V, yOriginRingHom_V]
    simp only [originOutputV, map_mul, map_pow, hU, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul]

def originNeighborhood : Scheme := Spec (CommRingCat.of (LocalizedOrigin a b))
def originNeighborhoodInclusion : originNeighborhood a b ⟶ projectiveScheme (sourceCurve a b) :=
  Spec.map (CommRingCat.ofHom (originLocalizationMap a b)) ≫ inputYChartInclusion (sourceCurve a b)
def originNeighborhoodMap : originNeighborhood a b ⟶ projectiveScheme (targetCurve a b) :=
  Spec.map (CommRingCat.ofHom (localizedOriginMap a b).toRingHom) ≫ inputYChartInclusion (targetCurve a b)
def originNeighborhoodLift : Spec (CommRingCat.of R) ⟶ originNeighborhood a b :=
  Spec.map (CommRingCat.ofHom (originEvaluation a b))

@[reassoc] theorem originNeighborhoodLift_source :
    originNeighborhoodLift a b ≫ originNeighborhoodInclusion a b = yOriginSection (sourceCurve a b) := by
  simp only [originNeighborhoodLift, originNeighborhoodInclusion, yOriginSection,
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (originEvaluation_map a b)

@[reassoc] theorem originNeighborhoodLift_target :
    originNeighborhoodLift a b ≫ originNeighborhoodMap a b = yOriginSection (targetCurve a b) := by
  simp only [originNeighborhoodLift, originNeighborhoodMap, yOriginSection,
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact originEvaluation_target a b

#print axioms originEvaluation_target
#print axioms originNeighborhoodLift_source
#print axioms originNeighborhoodLift_target
end VasiuICM.DeuringThreeCandidate
