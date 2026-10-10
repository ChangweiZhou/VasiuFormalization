import RequestProject.Vasiu.WeierstrassCubicScalingProjective
import RequestProject.Vasiu.StandardModularLevelThreeNormalCoordinates

/-!
# Projective normalization of the original integral universal family

The unit `(B+C)/C` already constructed in the original coefficient ring
defines an actual isomorphism from the normalized projective cubic to the
original universal projective cubic. Both maps are over that same coefficient
ring. Thus the normalization now has a geometric realization, beyond its
previous coordinate-equation identities.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory
open WeierstrassCubic

variable (R : Type) [CommRing R]

/-- The constructed projective cubic of the normalized universal equation. -/
def normalProjectiveCurve : Scheme := projectiveScheme (normalCurve R)

/-- The normalized family's structure map to the original integral base. -/
def normalProjectiveCurveToBase :
    normalProjectiveCurve R ⟶ Spec (CommRingCat.of (CoordinateRing R)) :=
  structureMorphism (normalCurve R)

/-- The actual universal normalization `(X:Y:Z) ↦ (u²X:u³Y:Z)`,
where `u = (B+C)/C`, as an isomorphism of projective schemes. -/
def projectiveNormalizationIso : normalProjectiveCurve R ≅
    StandardModularUniversalProjectiveCurve.projectiveCurve R :=
  projectiveScalingIso (universalCurve R) (normalizingUnit R)

@[reassoc] theorem projectiveNormalizationIso_hom_over :
    (projectiveNormalizationIso R).hom ≫
        StandardModularUniversalProjectiveCurve.projectiveCurveToBase R =
      normalProjectiveCurveToBase R :=
  projectiveScaling_over (universalCurve R) (normalizingUnit R)

@[reassoc] theorem projectiveNormalizationIso_inv_over :
    (projectiveNormalizationIso R).inv ≫ normalProjectiveCurveToBase R =
      StandardModularUniversalProjectiveCurve.projectiveCurveToBase R :=
  projectiveScalingInv_over (universalCurve R) (normalizingUnit R)

/-- The normalization's restriction to the genuine affine Z-chart. -/
@[reassoc] theorem zAwayι_projectiveNormalization :
    Proj.awayι (degree (normalCurve R)) (z (normalCurve R))
        (z_mem_degree (normalCurve R)) (by decide) ≫ (projectiveNormalizationIso R).hom =
      Spec.map (CommRingCat.ofHom
        (zChartScalingMap (universalCurve R) (normalizingUnit R))) ≫
        Proj.awayι (degree (universalCurve R)) (z (universalCurve R))
          (z_mem_degree (universalCurve R)) (by decide) :=
  zAwayι_projectiveScaling (universalCurve R) (normalizingUnit R)

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.projectiveNormalizationIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.projectiveNormalizationIso_hom_over
#print axioms VasiuICM.StandardModularIntegralLevelThree.projectiveNormalizationIso_inv_over
#print axioms VasiuICM.StandardModularIntegralLevelThree.zAwayι_projectiveNormalization
