import RequestProject.Vasiu.IntegralIntrinsicThreeTorsionComponents
import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreEmbedding

/-! Actual ambient embeddings of both produced integral torsion components. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
open AlgebraicGeometry CategoryTheory Limits
open WeierstrassCubic WeierstrassCubic.Tripling IntegralTorsionSections
variable (R : Type) [CommRing R]
local notation "A" => CoordinateRing R
local notation "a1" => a1Coord R
local notation "a3" => a3Coord R
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R
local instance : (curve a1 a3).IsElliptic := universalCurve_isElliptic R

private theorem components_inverse_inclusion :
    (intrinsicThreeTorsionComponentsIso R).inv ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    (coprod.mapIso (Iso.refl (Spec (CommRingCat.of A)))
      (affineTorsionSchemeIso R)).inv ≫
    (zeroFibreComponentsIso a1 a3 (integralTriplingDiscriminant_isUnit R)
      (coordinateThree_isUnit R)).hom ≫
    pullback.fst (projectiveTripling a1 a3 (integralTriplingDiscriminant_isUnit R))
      (zeroSection (curve a1 a3)) := by
  change (intrinsicThreeTorsionComponentsIso R).inv ≫
    projectiveTorsionInclusion (curve a1 a3) 3 = _
  rw [← intrinsicThreeTorsionZeroFibreIso_inclusion a1 a3
    (integralTriplingDiscriminant_isUnit R) (coordinateThree_isUnit R)]
  simp only [intrinsicThreeTorsionComponentsIso, Iso.trans_inv, Category.assoc,
    Iso.symm_inv, Iso.inv_hom_id_assoc]

@[reassoc] theorem intrinsicComponents_infinity_inclusion :
    (coprod.inl : Spec (CommRingCat.of A) ⟶ componentsScheme R) ≫
      (intrinsicThreeTorsionComponentsIso R).inv ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    zeroSection (universalCurve R) := by
  rw [components_inverse_inclusion]
  change coprod.inl ≫ coprod.map (𝟙 _) (affineTorsionSchemeIso R).inv ≫
    (zeroFibreComponentsIso a1 a3 (integralTriplingDiscriminant_isUnit R)
      (coordinateThree_isUnit R)).hom ≫ _ = _
  simp only [coprod.inl_map_assoc, Category.id_comp, zeroFibreComponentsIso,
    asIso_hom, zeroFibreComponentsMap, coprod.inl_desc_assoc,
    zeroInfinityFibreMap_fst]
  rfl

@[reassoc] theorem intrinsicComponents_affine_inclusion :
    (coprod.inr : Spec (CommRingCat.of ((universalTorsionData R).Alg)) ⟶
      componentsScheme R) ≫
      (intrinsicThreeTorsionComponentsIso R).inv ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    (affineTorsionSchemeIso R).inv ≫
      Spec.map (CommRingCat.ofHom (affineDivisionMap a1 a3)) ≫
      affineChartInclusion (curve a1 a3) := by
  rw [components_inverse_inclusion]
  change coprod.inr ≫ coprod.map (𝟙 _) (affineTorsionSchemeIso R).inv ≫
    (zeroFibreComponentsIso a1 a3 (integralTriplingDiscriminant_isUnit R)
      (coordinateThree_isUnit R)).hom ≫ _ = _
  simp only [coprod.inr_map_assoc, zeroFibreComponentsIso, asIso_hom,
    zeroFibreComponentsMap, coprod.inr_desc_assoc, zeroAffineFibreMap_fst]

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicComponents_infinity_inclusion
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicComponents_affine_inclusion
