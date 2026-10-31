import RequestProject.Vasiu.OriginalPrescribedCoefficientCartesianIso
import RequestProject.Vasiu.OriginalCoefficientGenericFiberProjection

/-! Genuine arithmetic generic fibres of the ORIGINAL stages, identified with
independently constructed rational prescribed stages by pasting actual squares. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime)
attribute [local instance] originalLocalRatAlgebra
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)

def awayOriginalStageArithmeticMap : Spec (.of (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ⟶ Spec (.of (basePrime p hp).localRing) :=
  (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).baseMap ≫ Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing (CoordinateRing (basePrime p hp).localRing)))

def awayRationalStageArithmeticGenericMap :
    Spec (.of (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property).carrier) ⟶ ICMGeometry.genericBase (basePrime p hp).localRing :=
  (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property).baseMap ≫ fixedGenericStructureMorphism p hp

 theorem awayOriginalRationalPrescribedStage_isPullback :
    IsPullback (awayOriginalRationalPrescribedStageMap p hp i) (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property).baseMap (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).baseMap (Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ))) := by
  apply IsPullback.of_iso_pullback _ (awayOriginalRationalPrescribedCartesianIso p hp i)
  · exact originalPrescribedCoefficientCartesianIso_fst (basePrime p hp).localRing ℚ (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property) (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property) rfl
  · exact originalPrescribedCoefficientCartesianIso_snd (basePrime p hp).localRing ℚ (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property) (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property) rfl
  · exact ⟨(originalPrescribedCoefficientStageMap_spec (basePrime p hp).localRing ℚ (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property) (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property) rfl).1⟩

/-- Pasting the genuine coefficient-base square with the independently fixed
rational coefficient generic square is the arithmetic generic-fibre square. -/
theorem awayOriginalStageArithmeticGeneric_isPullback :
    IsPullback (awayOriginalRationalPrescribedStageMap p hp i) (awayRationalStageArithmeticGenericMap p hp i)
      (awayOriginalStageArithmeticMap p hp i) (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing (FractionRing (basePrime p hp).localRing)))) :=
  (awayOriginalRationalPrescribedStage_isPullback p hp i).paste_vert
    (originalCoefficientGeneric_isPullback p hp)

/-- The rational target is D_i constructed over ℚ, not a renamed generic fibre. -/
def awayOriginalStageArithmeticGenericIso :
    pullback (awayOriginalStageArithmeticMap p hp i) (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing (FractionRing (basePrime p hp).localRing)))) ≅
      Spec (.of (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property).carrier) :=
  (awayOriginalStageArithmeticGeneric_isPullback p hp i).isoPullback.symm

@[reassoc] theorem awayOriginalStageArithmeticGenericIso_projection :
    (awayOriginalStageArithmeticGenericIso p hp i).hom ≫ awayOriginalRationalPrescribedStageMap p hp i =
      pullback.fst (awayOriginalStageArithmeticMap p hp i) (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing (FractionRing (basePrime p hp).localRing)))) :=
  (awayOriginalStageArithmeticGeneric_isPullback p hp i).isoPullback_inv_fst

@[reassoc] theorem awayOriginalStageArithmeticGenericIso_over :
    (awayOriginalStageArithmeticGenericIso p hp i).hom ≫
      awayRationalStageArithmeticGenericMap p hp i =
      pullback.snd (awayOriginalStageArithmeticMap p hp i) (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing (FractionRing (basePrime p hp).localRing)))) :=
  (awayOriginalStageArithmeticGeneric_isPullback p hp i).isoPullback_inv_snd

@[reassoc] theorem awayOriginalStageArithmeticGenericIso_first :
    (awayOriginalStageArithmeticGenericIso p hp i).hom ≫ (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property).first.val ≫
      originalUniversalCoefficientMap (basePrime p hp).localRing ℚ =
      pullback.fst (awayOriginalStageArithmeticMap p hp i) (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing (FractionRing (basePrime p hp).localRing)))) ≫ (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).first.val := by
  rw [← (originalPrescribedCoefficientStageMap_spec (basePrime p hp).localRing ℚ (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property) (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property) rfl).2.1,
    ← Category.assoc]
  have hproj := awayOriginalStageArithmeticGenericIso_projection p hp i
  dsimp only [awayOriginalRationalPrescribedStageMap] at hproj
  rw [hproj]

@[reassoc] theorem awayOriginalStageArithmeticGenericIso_second :
    (awayOriginalStageArithmeticGenericIso p hp i).hom ≫ (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property).second.val ≫
      originalUniversalCoefficientMap (basePrime p hp).localRing ℚ =
      pullback.fst (awayOriginalStageArithmeticMap p hp i) (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing (FractionRing (basePrime p hp).localRing)))) ≫ (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).second.val := by
  rw [← (originalPrescribedCoefficientStageMap_spec (basePrime p hp).localRing ℚ (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property) (originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational (basePrime p hp).localRing i).val (originalIndexToRational (basePrime p hp).localRing i).property) rfl).2.2,
    ← Category.assoc]
  have hproj := awayOriginalStageArithmeticGenericIso_projection p hp i
  dsimp only [awayOriginalRationalPrescribedStageMap] at hproj
  rw [hproj]
end VasiuICM
#print axioms VasiuICM.awayOriginalStageArithmeticGeneric_isPullback
#print axioms VasiuICM.awayOriginalStageArithmeticGenericIso
#print axioms VasiuICM.awayOriginalStageArithmeticGenericIso_projection
#print axioms VasiuICM.awayOriginalStageArithmeticGenericIso_over
#print axioms VasiuICM.awayOriginalStageArithmeticGenericIso_first
#print axioms VasiuICM.awayOriginalStageArithmeticGenericIso_second
