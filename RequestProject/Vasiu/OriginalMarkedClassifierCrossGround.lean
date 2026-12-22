import RequestProject.Vasiu.MarkedClassifyingMapCrossGround
import RequestProject.Vasiu.OriginalUniversalCoefficientCartesian
import RequestProject.Vasiu.OriginalMarkedClassifierCartesianProjection
import RequestProject.Vasiu.MarkedCartesianBaseMorphismUnique

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Ground naturality of the SAME chosen marked-family classifier and its
actual carrier projection, derived by marked Cartesian uniqueness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve WeierstrassCubic
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {T : Type} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
variable (M : OriginalMarkedFamily T)

 theorem classifierCrossGround_marks :
    M.family.one ≫ (classifierProjection S M ≫ originalUniversalCoefficientMap R S) =
      (Spec.map (CommRingCat.ofHom (classifierAlgHom S M).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (coordMap R S))) ≫ yOriginSection (universalCurve R) ∧
    M.first.val ≫ (classifierProjection S M ≫ originalUniversalCoefficientMap R S) =
      (Spec.map (CommRingCat.ofHom (classifierAlgHom S M).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (coordMap R S))) ≫ (universalMarkedPresentation R).firstSection ∧
    M.second.val ≫ (classifierProjection S M ≫ originalUniversalCoefficientMap R S) =
      (Spec.map (CommRingCat.ofHom (classifierAlgHom S M).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (coordMap R S))) ≫ (universalMarkedPresentation R).secondSection := by
  refine ⟨?_,?_,?_⟩
  · rw [← Category.assoc,classifierProjection_origin,Category.assoc]
    change _ ≫ ((universalAbelianScheme S).one ≫ originalUniversalCoefficientMap R S) = _
    have h0 : (universalAbelianScheme R).one = yOriginSection (universalCurve R) := rfl
    rw [originalUniversalCoefficientMap_origin,h0,Category.assoc]
  · rw [← Category.assoc,classifierProjection_first,Category.assoc]
    have hk := originalUniversalCoefficientMap_first R S
    rw [universalIntrinsicFirst_val,universalIntrinsicFirst_val] at hk
    rw [hk,Category.assoc]
  · rw [← Category.assoc,classifierProjection_second,Category.assoc]
    have hk := originalUniversalCoefficientMap_second R S
    rw [universalIntrinsicSecond_val,universalIntrinsicSecond_val] at hk
    rw [hk,Category.assoc]

 theorem classifierSpec_crossGround :
    Spec.map (CommRingCat.ofHom (classifierAlgHom S M).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (coordMap R S)) =
    Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) := by
  let F := Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)
  let H := Spec.map (CommRingCat.ofHom (classifierAlgHom S M).toRingHom)
  let q := Spec.map (CommRingCat.ofHom (coordMap R S))
  have hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    dsimp only [F]
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact (classifierAlgHom R M).commutes r
  have hH : (H ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    dsimp only [H,q]
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    ext r
    change classifierAlgHom S M (coordMap R S (algebraMap R (CoordinateRing R) r)) =
      algebraMap R T r
    rw [coordMap_algebraMap,(classifierAlgHom S M).commutes,
      ← IsScalarTower.algebraMap_apply R S T]
  have hcart := (classifierProjection_cartesian S M).paste_horiz
    (originalUniversalCoefficientMap_cartesian R S)
  have hm := classifierCrossGround_marks R S M
  exact markedCartesianBaseMorphism_unique R M.family.hom (H ≫ q) F hH hF
    (classifierProjection S M ≫ originalUniversalCoefficientMap R S)
    (classifierProjection R M) hcart (classifierProjection_cartesian R M)
    M.family.one M.first.val M.second.val M.family.one_hom M.first.property M.second.property
    hm.1 (classifierProjection_origin R M)
    hm.2.1 (classifierProjection_first R M)
    hm.2.2 (classifierProjection_second R M)

 theorem classifierAlgHom_crossGround :
    coordinateAlgHomRestrictGround R S (classifierAlgHom S M) = classifierAlgHom R M := by
  apply algHom_eq_of_spec_eq
  change Spec.map (CommRingCat.ofHom (coordMap R S) ≫
    CommRingCat.ofHom (classifierAlgHom S M).toRingHom) = _
  rw [Spec.map_comp]
  exact classifierSpec_crossGround R S M

 theorem classifierProjection_crossGround :
    classifierProjection S M ≫ originalUniversalCoefficientMap R S =
      classifierProjection R M := by
  have hcart := (classifierProjection_cartesian S M).paste_horiz
    (originalUniversalCoefficientMap_cartesian R S)
  rw [classifierSpec_crossGround R S M] at hcart
  have hm := classifierCrossGround_marks R S M
  rw [classifierSpec_crossGround R S M] at hm
  exact markedCartesianComparison_unique (universalMarkedPresentation R)
    (classifierAlgHom R M).toRingHom M.family.hom
    (classifierProjection S M ≫ originalUniversalCoefficientMap R S) hcart
    (classifierProjection R M) (classifierProjection_cartesian R M)
    M.family.one M.first.val M.second.val M.family.one_hom M.first.property M.second.property
    hm.1 (classifierProjection_origin R M)
    hm.2.1 (classifierProjection_first R M)
    hm.2.2 (classifierProjection_second R M)

@[reassoc] theorem classifierProjectedSection_crossGround
    (P : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    (classifierProjectedSection S M P).val ≫ originalUniversalCoefficientMap R S =
      (classifierProjectedSection R M P).val := by
  change (P.val ≫ classifierProjection S M) ≫ originalUniversalCoefficientMap R S =
    P.val ≫ classifierProjection R M
  rw [Category.assoc,classifierProjection_crossGround]
end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierSpec_crossGround
#print axioms VasiuICM.OriginalMarkedFamily.classifierAlgHom_crossGround
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjection_crossGround
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjectedSection_crossGround
