import RequestProject.Vasiu.IntegralTriplingAffineDivision
import RequestProject.Vasiu.WeierstrassCubicIntrinsicTripling
import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreSchemeIso

/-! The actual integral intrinsic multiplication-by-three kernel, as its
origin and the produced eight-section affine algebra. All maps retain the
original coefficient base; this is not yet a labeling by the constant group. -/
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

theorem integralTriplingDiscriminant_isUnit :
    IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)) :=
  ((a3Coord_isUnit R).pow 3).mul (smoothFactor_isUnit R)

def affineTorsionSchemeIso :
    Spec (CommRingCat.of (AffineDivisionRing a1 a3)) ≅
      Spec (CommRingCat.of ((universalTorsionData R).Alg)) :=
  (Scheme.Spec.mapIso
    (IntegralTriplingAffineDivision.affineDivisionEquiv R).toRingEquiv.toCommRingCatIso.op).symm

@[reassoc] theorem affineTorsionSchemeIso_over :
    (affineTorsionSchemeIso R).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A ((universalTorsionData R).Alg))) =
    Spec.map (CommRingCat.ofHom (algebraMap A (AffineDivisionRing a1 a3))) := by
  change Spec.map (CommRingCat.ofHom
    (IntegralTriplingAffineDivision.affineDivisionEquiv R).symm.toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IntegralTriplingAffineDivision.affineDivisionEquiv R).symm.toAlgHom.comp_algebraMap

def componentsScheme : Scheme :=
  Spec (CommRingCat.of A) ⨿ Spec (CommRingCat.of ((universalTorsionData R).Alg))

def componentsStructure : componentsScheme R ⟶ Spec (CommRingCat.of A) :=
  coprod.desc (𝟙 _) (Spec.map (CommRingCat.ofHom
    (algebraMap A ((universalTorsionData R).Alg))))

def intrinsicThreeTorsionComponentsIso :
    (projectiveTorsionScheme (universalCurve R) 3).carrier ≅ componentsScheme R :=
  intrinsicThreeTorsionZeroFibreIso a1 a3
    (integralTriplingDiscriminant_isUnit R) (coordinateThree_isUnit R) ≪≫
  (zeroFibreComponentsIso a1 a3
    (integralTriplingDiscriminant_isUnit R) (coordinateThree_isUnit R)).symm ≪≫
  coprod.mapIso (Iso.refl _) (affineTorsionSchemeIso R)

private theorem componentsMap_over :
    (coprod.mapIso (Iso.refl (Spec (CommRingCat.of A)))
      (affineTorsionSchemeIso R)).hom ≫ componentsStructure R =
    coprod.desc (𝟙 _) (Spec.map (CommRingCat.ofHom
      (algebraMap A (AffineDivisionRing a1 a3)))) := by
  apply coprod.hom_ext
  · simp only [coprod.mapIso_hom, Category.assoc, coprod.inl_map_assoc,
      componentsStructure, coprod.inl_desc, Iso.refl_hom, Category.id_comp]
  · simp only [coprod.mapIso_hom, Category.assoc, coprod.inr_map_assoc,
      componentsStructure, coprod.inr_desc, affineTorsionSchemeIso_over]

@[reassoc] theorem intrinsicThreeTorsionComponentsIso_over :
    (intrinsicThreeTorsionComponentsIso R).hom ≫ componentsStructure R =
      (projectiveTorsionScheme (universalCurve R) 3).hom := by
  rw [intrinsicThreeTorsionComponentsIso, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, Category.assoc, componentsMap_over,
    ← zeroFibreComponentsIso_over a1 a3
      (integralTriplingDiscriminant_isUnit R) (coordinateThree_isUnit R),
    Iso.symm_hom, Iso.inv_hom_id_assoc]
  exact intrinsicThreeTorsionZeroFibreIso_over a1 a3
    (integralTriplingDiscriminant_isUnit R) (coordinateThree_isUnit R)

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicThreeTorsionComponentsIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicThreeTorsionComponentsIso_over
