import RequestProject.Vasiu.AwayOriginalFullBelowThreeGeometry
import RequestProject.Vasiu.AwayOriginalFullLevelPresentation

/-! Actual good base level, smooth finite tower, and per-level presentations.
No generic Shimura identification or healthy-regular extension property is
asserted or supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance fullArithmeticTowerTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

/-- The actual principal-three compact-open subgroup from the ORIGINAL
integer-level index; not a supplied good level. -/
def awayOriginalFullBaseLevel : CompactOpenSubgroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  (awayOriginalPrincipalCompactLevel p hp
    (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing))).val

@[simp] theorem awayOriginalFullBaseLevel_toSubgroup :
    (awayOriginalFullBaseLevel p hp).toSubgroup =
      generalLinearTwoAwayFromPPrincipalLevel p hp 3 := rfl

theorem awayOriginalFullFiniteLevelSystem_isSmoothTower :
    IsSmoothLevelTower (awayOriginalFullFiniteLevelSystem p hp hp5)
      (awayOriginalFullBaseLevel p hp) :=
  awayFullLevel_isSmoothTower p hp hp5
    (awayOriginalFullFiniteLevelSystem p hp hp5)
    (awayOriginalFullBaseLevel p hp)
    (awayOriginalFullBaseLevel_toSubgroup p hp)

/-- Exact field-shaped adapter: every level below the actual good base level
has the produced finite-transition presentation of its actual projection. -/
def awayOriginalFullFiniteLevelSystem_levelPresentation
    {U : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))}
    (hU : U.toSubgroup ≤ (awayOriginalFullBaseLevel p hp).toSubgroup) :
    ProEtale.FiniteTransitionProEtaleCoverData
      ((awayOriginalFullFiniteLevelSystem p hp hp5) U).proj :=
  awayOriginalFullCompactOpenLevelPresentation p hp hp5 U
    (hU.trans (le_of_eq (awayOriginalFullBaseLevel_toSubgroup p hp)))

/-- Pro-étale cover at the actual principal-three quotient, not merely at the
coefficient scheme. -/
theorem awayOriginalFullFiniteLevelSystem_proEtaleAtBaseLevel :
    ProEtale.IsVasiuProEtaleCover
      ((awayOriginalFullFiniteLevelSystem p hp hp5)
        (awayOriginalFullBaseLevel p hp)).proj :=
  (awayOriginalFullFiniteLevelSystem_levelPresentation p hp hp5
    (U := awayOriginalFullBaseLevel p hp) le_rfl).proEtale

end VasiuICM
#print axioms VasiuICM.awayOriginalFullBaseLevel
#print axioms VasiuICM.awayOriginalFullFiniteLevelSystem_isSmoothTower
#print axioms VasiuICM.awayOriginalFullFiniteLevelSystem_levelPresentation
#print axioms VasiuICM.awayOriginalFullFiniteLevelSystem_proEtaleAtBaseLevel
