import RequestProject.Vasiu.AwayOriginalFullCompactOpenQuotient
import RequestProject.Vasiu.AwayOriginalFullLevelLimitReceiver

/-! The produced full compact-open quotient system has the
SAME original prescribed limit, with its actual quotient projections. This is
not a generic-source identification or a healthy extension-property claim. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance fullCompactOpenLimitTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

 def awayOriginalFullCompactOpenDiagram : AwayFullQuotientIndex p hp ⥤ Scheme :=
  awayFullQuotientDiagram p hp hp5 (awayOriginalFullFiniteLevelSystem p hp hp5)

 def awayOriginalFullCompactOpenLimitCone : Cone (awayOriginalFullCompactOpenDiagram p hp hp5) :=
  awayFullOriginalLimitCone p hp hp5 (awayOriginalFullFiniteLevelSystem p hp hp5)

@[simp] theorem awayOriginalFullCompactOpenLimitCone_apex :
    (awayOriginalFullCompactOpenLimitCone p hp hp5).pt =
      originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) := rfl

@[simp] theorem awayOriginalFullCompactOpenLimitCone_projection
    (U : AwayFullQuotientIndex p hp) :
    (awayOriginalFullCompactOpenLimitCone p hp hp5).π.app U =
      (awayOriginalFullCompactOpenQuotient p hp hp5 U).proj := rfl

 theorem awayOriginalFullCompactOpenLimitCone_projection_composite
    (U : AwayFullQuotientIndex p hp) :
    (awayOriginalFullCompactOpenLimitCone p hp hp5).π.app U =
      awayCompactOpenOriginalLimitQuotientMap p hp hp5
        (awayOriginalCompactOpenNormalCore p hp hp5 U).ambient
        (awayOriginalCompactOpenNormalCore p hp hp5 U).ambient_le ≫
      awayOriginalCoreResidualQuotientMap p hp hp5 U
        (awayOriginalCompactOpenNormalCore p hp hp5 U) := rfl

 def awayOriginalFullCompactOpenLimitCone_isLimit :
    IsLimit (awayOriginalFullCompactOpenLimitCone p hp hp5) :=
  awayFullOriginalLimitCone_isLimit p hp hp5 (awayOriginalFullFiniteLevelSystem p hp hp5)

/-- Exact all-level universal-property field, on the original represented
compact-open levels and original limit, not a chosen replacement limit. -/
 theorem awayOriginalFullCompactOpen_isLimitOfLevels
    {Z : Scheme}
    (g : ∀ U : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)),
      Z ⟶ (awayOriginalFullFiniteLevelSystem p hp hp5 U).Q)
    (hg : ∀ {U V : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))}
      (h : U.toSubgroup ≤ V.toSubgroup),
      g U ≫ (awayOriginalFullFiniteLevelSystem p hp hp5).transition h = g V) :
    ∃! v : Z ⟶ originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing),
      ∀ U, v ≫ (awayOriginalFullFiniteLevelSystem p hp hp5 U).proj = g U :=
  awayOriginalFullLevel_isLimitOfLevels p hp hp5
    (awayOriginalFullFiniteLevelSystem p hp hp5) g hg

end VasiuICM
#print axioms VasiuICM.awayOriginalFullCompactOpenLimitCone_isLimit
#print axioms VasiuICM.awayOriginalFullCompactOpen_isLimitOfLevels
