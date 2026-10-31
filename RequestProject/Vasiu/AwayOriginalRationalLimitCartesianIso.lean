import RequestProject.Vasiu.AwayOriginalRationalStageOverNatIso
import RequestProject.Vasiu.OverLimitBaseChangeComparison

/-! SAME original full limit versus the independently constructed rational
prescribed tower, on the checked equivalent prime-to-p index. No action
equivariance or identification with a separately specified Shimura variety. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime)
attribute [local instance] originalLocalRatAlgebra

def awayOriginalRationalLimitCartesianIso :
    awayRationalPrescribedLimitScheme p hp ≅
      pullback (originalPrescribedDrinfeldLimitBase (basePrime p hp).localRing)
        (Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ))) :=
  overLimitBaseChangeCarrierIso
    (Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ)))
    (originalPrescribedDrinfeldCoefficientOverLimitCone (basePrime p hp).localRing)
    (awayRationalPrescribedOverLimitCone p hp)
    (originalPrescribedDrinfeldCoefficientOverLimitCone_isLimit (basePrime p hp).localRing)
    (awayRationalPrescribedOverLimitCone_isLimit p hp)
    (awayOriginalRationalStageOverNatIso p hp)

@[reassoc] theorem awayOriginalRationalLimitCartesianIso_snd :
    (awayOriginalRationalLimitCartesianIso p hp).hom ≫ pullback.snd _ _ =
      awayRationalPrescribedLimitBase p hp :=
  overLimitBaseChangeCarrierIso_snd _ _ _ _ _ _

/-- Actual full coefficient restriction, retaining the original apex. -/
def awayOriginalRationalLimitMap :
    awayRationalPrescribedLimitScheme p hp ⟶
      originalPrescribedDrinfeldLimitScheme (basePrime p hp).localRing :=
  (awayOriginalRationalLimitCartesianIso p hp).hom ≫ pullback.fst _ _

@[reassoc] theorem awayOriginalRationalLimitMap_projection
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    awayOriginalRationalLimitMap p hp ≫
      originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing i =
      awayRationalPrescribedLimitProjection p hp i ≫
        awayOriginalRationalPrescribedStageMap p hp i := by
  have h := overLimitBaseChangeCarrierIso_fst_projection
    (Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ)))
    (originalPrescribedDrinfeldCoefficientOverLimitCone (basePrime p hp).localRing)
    (awayRationalPrescribedOverLimitCone p hp)
    (originalPrescribedDrinfeldCoefficientOverLimitCone_isLimit (basePrime p hp).localRing)
    (awayRationalPrescribedOverLimitCone_isLimit p hp)
    (awayOriginalRationalStageOverNatIso p hp) (op i)
  change (awayOriginalRationalLimitCartesianIso p hp).hom ≫
      pullback.fst _ _ ≫ originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing i =
    awayRationalPrescribedLimitProjection p hp i ≫
      (awayOriginalRationalPrescribedCartesianIso p hp i).hom ≫ pullback.fst _ _ at h
  have hi := originalPrescribedCoefficientCartesianIso_fst (basePrime p hp).localRing ℚ
    (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property)
    (originalPrescribedDrinfeldAlgebra ℚ
      (originalIndexToRational (basePrime p hp).localRing i).val
      (originalIndexToRational (basePrime p hp).localRing i).property) rfl
  change (awayOriginalRationalPrescribedCartesianIso p hp i).hom ≫ pullback.fst _ _ =
    awayOriginalRationalPrescribedStageMap p hp i at hi
  rw [hi] at h
  exact (Category.assoc _ _ _).trans h

@[reassoc] theorem awayOriginalRationalLimitMap_over :
    awayOriginalRationalLimitMap p hp ≫
      originalPrescribedDrinfeldLimitBase (basePrime p hp).localRing =
    awayRationalPrescribedLimitBase p hp ≫
      Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ)) := by
  unfold awayOriginalRationalLimitMap
  rw [Category.assoc,pullback.condition,← Category.assoc,
    awayOriginalRationalLimitCartesianIso_snd]

theorem awayOriginalRationalLimit_isPullback :
    IsPullback (awayOriginalRationalLimitMap p hp)
      (awayRationalPrescribedLimitBase p hp)
      (originalPrescribedDrinfeldLimitBase (basePrime p hp).localRing)
      (Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ))) := by
  apply IsPullback.of_iso_pullback ⟨awayOriginalRationalLimitMap_over p hp⟩
    (awayOriginalRationalLimitCartesianIso p hp)
  · rfl
  · exact awayOriginalRationalLimitCartesianIso_snd p hp
end VasiuICM
#print axioms VasiuICM.awayOriginalRationalLimitCartesianIso
#print axioms VasiuICM.awayOriginalRationalLimitMap_projection
#print axioms VasiuICM.awayOriginalRationalLimit_isPullback
