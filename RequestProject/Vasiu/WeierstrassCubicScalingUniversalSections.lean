import RequestProject.Vasiu.WeierstrassCubicScalingOrigin
import RequestProject.Vasiu.WeierstrassCubicScalingAffineSections
import RequestProject.Vasiu.StandardModularProjectiveNormalization
import RequestProject.Vasiu.StandardModularDistinguishedThreeAnnihilation

/-!
# The original universal normalization preserves its actual marked sections

The normalized sections `(0,0)` and `(d,d)` are literal sections of the
constructed normalized projective cubic. The normalization isomorphism
carries them to the existing `firstDistinguishedSection` and
`secondDistinguishedSection` on the original universal projective curve.
It also preserves the actual origin section.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory NeronModelInfra WeierstrassCubic

variable (R : Type) [CommRing R]

/-- The actual first section of the normalized projective universal equation. -/
def normalFirstDistinguishedSection : SchemeHomOver
    (𝟙 (Spec (CommRingCat.of (CoordinateRing R)))) (structureMorphism (normalCurve R)) :=
  ⟨affineAlgSection (normalCurve R)
      (affineEquationAlgHom (normalCurve R) (firstLevelPoint_onNormalCurve R)),
    affineAlgSection_over _ _⟩

/-- The actual second section of the normalized projective universal equation. -/
def normalSecondDistinguishedSection : SchemeHomOver
    (𝟙 (Spec (CommRingCat.of (CoordinateRing R)))) (structureMorphism (normalCurve R)) :=
  ⟨affineAlgSection (normalCurve R)
      (affineEquationAlgHom (normalCurve R) (secondLevelPoint_onNormalCurve R)),
    affineAlgSection_over _ _⟩

@[reassoc] theorem projectiveNormalization_origin :
    yOriginSection (normalCurve R) ≫ (projectiveNormalizationIso R).hom =
      yOriginSection (universalCurve R) :=
  projectiveScaling_origin (universalCurve R) (normalizingUnit R)

/-- The geometric normalization carries the actual normalized first section to the original one. -/
@[reassoc] theorem projectiveNormalization_firstDistinguishedSection :
    (normalFirstDistinguishedSection R).1 ≫ (projectiveNormalizationIso R).hom =
      (firstDistinguishedSection R).1 := by
  change affineAlgSection (normalCurve R)
      (affineEquationAlgHom (normalCurve R) (firstLevelPoint_onNormalCurve R)) ≫
        projectiveScaling (universalCurve R) (normalizingUnit R) =
    affineAlgSection (universalCurve R)
      (affineEquationAlgHom (universalCurve R) (firstLevelPoint_onCurve R))
  apply affineAlgSection_projectiveScaling_of_coordinates
  · change (normalizingUnit R : CoordinateRing R) ^ 2 *
        affineEquationAlgHom (normalCurve R) (firstLevelPoint_onNormalCurve R)
          (affineX (normalCurve R)) =
      affineEquationAlgHom (universalCurve R) (firstLevelPoint_onCurve R)
        (affineX (universalCurve R))
    simp only [affineEquationAlgHom_X, mul_zero]
  · change (normalizingUnit R : CoordinateRing R) ^ 3 *
        affineEquationAlgHom (normalCurve R) (firstLevelPoint_onNormalCurve R)
          (affineY (normalCurve R)) =
      affineEquationAlgHom (universalCurve R) (firstLevelPoint_onCurve R)
        (affineY (universalCurve R))
    simp only [affineEquationAlgHom_Y, mul_zero]

/-- The geometric normalization carries the actual normalized second section to the original one. -/
@[reassoc] theorem projectiveNormalization_secondDistinguishedSection :
    (normalSecondDistinguishedSection R).1 ≫ (projectiveNormalizationIso R).hom =
      (secondDistinguishedSection R).1 := by
  change affineAlgSection (normalCurve R)
      (affineEquationAlgHom (normalCurve R) (secondLevelPoint_onNormalCurve R)) ≫
        projectiveScaling (universalCurve R) (normalizingUnit R) =
    affineAlgSection (universalCurve R)
      (affineEquationAlgHom (universalCurve R) (secondLevelPoint_onCurve R))
  apply affineAlgSection_projectiveScaling_of_coordinates
  · change (normalizingUnit R : CoordinateRing R) ^ 2 *
        affineEquationAlgHom (normalCurve R) (secondLevelPoint_onNormalCurve R)
          (affineX (normalCurve R)) =
      affineEquationAlgHom (universalCurve R) (secondLevelPoint_onCurve R)
        (affineX (universalCurve R))
    simp only [affineEquationAlgHom_X]
    change (normalizingUnit R : CoordinateRing R) ^ 2 *
      ((↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 2 * cCoord R) = cCoord R
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  · change (normalizingUnit R : CoordinateRing R) ^ 3 *
        affineEquationAlgHom (normalCurve R) (secondLevelPoint_onNormalCurve R)
          (affineY (normalCurve R)) =
      affineEquationAlgHom (universalCurve R) (secondLevelPoint_onCurve R)
        (affineY (universalCurve R))
    simp only [affineEquationAlgHom_Y]
    rw [normalSecondCoord_eq_scaled_y, ← mul_assoc, ← mul_pow,
      Units.mul_inv, one_pow, one_mul]

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.projectiveNormalization_origin
#print axioms VasiuICM.StandardModularIntegralLevelThree.projectiveNormalization_firstDistinguishedSection
#print axioms VasiuICM.StandardModularIntegralLevelThree.projectiveNormalization_secondDistinguishedSection
