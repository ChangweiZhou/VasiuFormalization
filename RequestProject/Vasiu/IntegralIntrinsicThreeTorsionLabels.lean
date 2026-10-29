import RequestProject.Vasiu.IntegralIntrinsicThreeTorsionEmbedding
import RequestProject.Vasiu.IntegralTriplingAffineDivisionReadback
import RequestProject.Vasiu.WeierstrassCubicAffinePointSections

/-! Literal component evaluations map to the actual integral affine sections. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
open AlgebraicGeometry CategoryTheory Limits
open WeierstrassCubic WeierstrassCubic.Tripling IntegralTorsionSections
open IntegralTriplingAffineDivision
variable (R : Type) [CommRing R]
local notation "A" => CoordinateRing R
local notation "a1" => a1Coord R
local notation "a3" => a3Coord R
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

def torsionLabelEvaluation (i : Fin 4 × Bool) :
    (universalTorsionData R).Alg →ₐ[A] A where
  __ := (universalTorsionData R).evalPt i
  commutes' a := (universalTorsionData R).evalPt_am i a

def affineTorsionLabel (i : Fin 4 × Bool) :
    AffineCoordinateRing (universalCurve R) →ₐ[A] A :=
  (torsionLabelEvaluation R i).comp ((affineDivisionEquiv R).toAlgHom.comp
    (Ideal.Quotient.mkₐ A (affineDivisionIdeal a1 a3)))

@[simp] theorem affineTorsionLabel_x (i : Fin 4 × Bool) :
    affineTorsionLabel R i (affineX (universalCurve R)) = xCoordinates R i.1 :=
  affineDivisionEquiv_eval_x R i

@[simp] theorem affineTorsionLabel_y (i : Fin 4 × Bool) :
    affineTorsionLabel R i (affineY (universalCurve R)) = yCoordinates R i.1 i.2 :=
  affineDivisionEquiv_eval_y R i

@[reassoc] theorem intrinsicComponents_label_inclusion (i : Fin 4 × Bool) :
    Spec.map (CommRingCat.ofHom ((universalTorsionData R).evalPt i)) ≫
      (coprod.inr : Spec (CommRingCat.of ((universalTorsionData R).Alg)) ⟶
        componentsScheme R) ≫
      (intrinsicThreeTorsionComponentsIso R).inv ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    affineAlgSection (universalCurve R) (affineTorsionLabel R i) := by
  rw [intrinsicComponents_affine_inclusion]
  change Spec.map (CommRingCat.ofHom ((universalTorsionData R).evalPt i)) ≫
    Spec.map (CommRingCat.ofHom (affineDivisionEquiv R).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (affineDivisionMap a1 a3)) ≫
    affineChartInclusion (universalCurve R) = _
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  rfl

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.affineTorsionLabel_x
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.affineTorsionLabel_y
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicComponents_label_inclusion
