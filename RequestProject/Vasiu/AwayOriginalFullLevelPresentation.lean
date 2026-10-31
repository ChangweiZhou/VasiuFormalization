import RequestProject.Vasiu.AwayBelowThreeOverLimitRealization
import RequestProject.Vasiu.AwayOriginalFullLevelLimitReceiver
import RequestProject.Vasiu.AwayOriginalFullCompactOpenQuotient

/-! Per-level finite-transition presentation transported along the produced
canonical quotient iso, retaining the original full apex. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance fullPresentationTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
variable (D : FiniteLevelSystem (awayOriginalRepresentedLimitAction p hp hp5))

theorem awayFullLevelBelow_projection_eq
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    (D U.val).proj = awayBelowThreeLevelProjection p hp hp5 U ≫
      (awayFullLevelBelowComparison p hp hp5 D U).inv := by
  apply (cancel_mono (awayFullLevelBelowComparison p hp hp5 D U).hom).mp
  rw [awayFullLevelBelowComparison_projection]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

def awayFullLevelBelow_finiteTransitionPresentation
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    ProEtale.FiniteTransitionProEtaleCoverData (D U.val).proj := by
  rw [awayFullLevelBelow_projection_eq p hp hp5 D U]
  exact (awayBelowThreeLevelProjection_finiteTransitionPresentation p hp hp5 U).postcompose
    (awayFullLevelBelowComparison p hp hp5 D U).inv inferInstance inferInstance

/-- Actual new fullsystem; no presentation argument. The source is literally
its original limit projection, including the internally produced core quotient. -/
def awayOriginalFullCompactOpenLevelPresentation
    (U : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
    (hU : U.toSubgroup ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    ProEtale.FiniteTransitionProEtaleCoverData
      ((awayOriginalFullFiniteLevelSystem p hp hp5) U).proj :=
  awayFullLevelBelow_finiteTransitionPresentation p hp hp5
    (awayOriginalFullFiniteLevelSystem p hp hp5) ⟨U,hU⟩

end VasiuICM
#print axioms VasiuICM.awayFullLevelBelow_finiteTransitionPresentation
#print axioms VasiuICM.awayOriginalFullCompactOpenLevelPresentation
