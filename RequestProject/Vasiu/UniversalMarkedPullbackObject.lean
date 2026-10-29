import RequestProject.Vasiu.UniversalAbelianRelativeDimension
import RequestProject.Vasiu.IntegralUniversalIntrinsicDrinfeldBasis
import RequestProject.Vasiu.OriginalLocalMarkedPresentation
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift

/-! Actual inverse objects for fixed-ground affine classification. Geometry,
full intrinsic ordered basis and the three-unit condition are produced from
the original universal family under the literal coefficient morphism. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    (phi : CoordinateRing R →ₐ[R] T)

def universalMarkedPullbackObject : AbelianSchemeCore (Spec (.of T)) :=
  (universalAbelianScheme R).baseChange (Spec.map (CommRingCat.ofHom phi.toRingHom))

instance universalMarkedPullbackObject_relativeOne :
    SmoothOfRelativeDimension 1 (universalMarkedPullbackObject R phi).hom := by
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  change SmoothOfRelativeDimension 1
    (pullback.snd (universalAbelianScheme R).hom (Spec.map (CommRingCat.ofHom phi.toRingHom)))
  exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _ inferInstance

def universalMarkedPullbackFirst : SchemeHomOver (𝟙 (Spec (.of T)))
    (universalMarkedPullbackObject R phi).hom :=
  (universalAbelianScheme R).localMarkedLiftSection
    (Spec.map (CommRingCat.ofHom phi.toRingHom)) (universalIntrinsicFirst R)

def universalMarkedPullbackSecond : SchemeHomOver (𝟙 (Spec (.of T)))
    (universalMarkedPullbackObject R phi).hom :=
  (universalAbelianScheme R).localMarkedLiftSection
    (Spec.map (CommRingCat.ofHom phi.toRingHom)) (universalIntrinsicSecond R)

theorem universalMarkedPullback_isDrinfeldBasis :
    (universalMarkedPullbackObject R phi).toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _)
      (universalMarkedPullbackFirst R phi) (universalMarkedPullbackSecond R phi) := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let k := Spec.map (CommRingCat.ofHom phi.toRingHom)
  let P := GoodReductionJacobian.schemeHomOverComp k (Category.comp_id k) (universalIntrinsicFirst R)
  let Q := GoodReductionJacobian.schemeHomOverComp k (Category.comp_id k) (universalIntrinsicSecond R)
  have hb : G.IsDrinfeldBasisOver 3 k P Q :=
    CommGroupSchemeOver.IsDrinfeldBasisOver.test_natural G (𝟙 _) k k
      (Category.comp_id k) 3 (universalIntrinsicFirst R) (universalIntrinsicSecond R)
      (universalIntrinsic_isDrinfeldBasis R)
  exact CommGroupSchemeOver.IsDrinfeldBasisOver.actualBaseChange G k 3 P Q hb

include phi in
theorem universalMarkedPullback_three_isUnit : IsUnit (3 : T) := by
  have h : phi.toRingHom (3 : CoordinateRing R) = (3 : T) := map_natCast phi.toRingHom 3
  exact h ▸ (coordinateThree_isUnit R).map phi.toRingHom

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullbackObject
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullbackObject_relativeOne
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullback_isDrinfeldBasis
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalMarkedPullback_three_isUnit
