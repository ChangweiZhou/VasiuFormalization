import RequestProject.Vasiu.IntegralIntrinsicThreeTorsionLabels
import RequestProject.Vasiu.IntegralThreeTorsionSchemeSections

/-! Actual integral coordinate sections factor through the native [3]-kernel;
therefore their third multiples equal the original identity morphism. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
open AlgebraicGeometry CategoryTheory Limits
open WeierstrassCubic IntegralTorsionSections
variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

theorem affineTorsionLabel_eq_coordinateAlgHom (i : Fin 4 × Bool) :
    affineTorsionLabel R i = coordinateAlgHom R i.1 i.2 := by
  apply affineCoordinateAlgHom_ext (universalCurve R)
  · rw [affineTorsionLabel_x, coordinateAlgHom_X]
  · rw [affineTorsionLabel_y, coordinateAlgHom_Y]

def coordinateTorsionLift (i : Fin 4 × Bool) :
    Spec (CommRingCat.of (CoordinateRing R)) ⟶
      (projectiveTorsionScheme (universalCurve R) 3).carrier :=
  Spec.map (CommRingCat.ofHom ((universalTorsionData R).evalPt i)) ≫
    coprod.inr ≫ (intrinsicThreeTorsionComponentsIso R).inv

@[reassoc] theorem coordinateTorsionLift_inclusion (i : Fin 4 × Bool) :
    coordinateTorsionLift R i ≫ projectiveTorsionInclusion (universalCurve R) 3 =
      coordinateSection R i.1 i.2 := by
  simp only [coordinateTorsionLift, Category.assoc,
    intrinsicComponents_label_inclusion, affineTorsionLabel_eq_coordinateAlgHom,
    coordinateSection]

theorem coordinateSection_multiplication_three (i : Fin 4 × Bool) :
    coordinateSection R i.1 i.2 ≫ projectiveMultiplicationBy (universalCurve R) 3 =
      yOriginSection (universalCurve R) := by
  have hover : projectiveTorsionInclusion (universalCurve R) 3 ≫
      structureMorphism (universalCurve R) =
      (projectiveTorsionScheme (universalCurve R) 3).hom :=
    (projectiveCommGroupScheme (universalCurve R)).torsionIncl_comp_hom 3
  calc
    coordinateSection R i.1 i.2 ≫ projectiveMultiplicationBy (universalCurve R) 3 =
        coordinateTorsionLift R i ≫
          projectiveTorsionInclusion (universalCurve R) 3 ≫
          projectiveMultiplicationBy (universalCurve R) 3 := by
            rw [← Category.assoc,coordinateTorsionLift_inclusion]
    _ = coordinateTorsionLift R i ≫
        (projectiveTorsionScheme (universalCurve R) 3).hom ≫
        yOriginSection (universalCurve R) := by rw [projectiveTorsionInclusion_multiplication]
    _ = coordinateSection R i.1 i.2 ≫ structureMorphism (universalCurve R) ≫
        yOriginSection (universalCurve R) := by
          rw [← hover]
          simp only [← Category.assoc,coordinateTorsionLift_inclusion]
    _ = yOriginSection (universalCurve R) := by
      rw [← Category.assoc,coordinateSection_over,Category.id_comp]

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.coordinateTorsionLift_inclusion
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.coordinateSection_multiplication_three
