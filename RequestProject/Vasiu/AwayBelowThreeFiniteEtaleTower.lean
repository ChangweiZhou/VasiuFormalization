import RequestProject.Vasiu.AwayBelowThreeOriginalLimit
import RequestProject.Vasiu.AwayBelowThreeCompactOpenTransitionGeometry
import RequestProject.Vasiu.AwayOriginalCompactOpenNormalCore
import RequestProject.Concrete.FiniteEtaleTower

/-! The unchanged actual below-K(3) quotient tower.  -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance belowTowerTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance belowTowerTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

instance awayBelowThreeLevelNonempty : Nonempty (AwayBelowThreeCompactOpenLevel p hp) :=
  ⟨awayOriginalPrincipalCompactLevel p hp
    (Classical.choice (inferInstance : Nonempty
      (ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))))⟩

instance awayBelowThreeLevelDirected :
    IsDirected (AwayBelowThreeCompactOpenLevel p hp) (· ≤ ·) where
  directed U V :=
    ⟨⟨U.val.inf V.val, (U.val.inf_le_left V.val).trans U.property⟩,
      U.val.inf_le_left V.val, U.val.inf_le_right V.val⟩

def awayBelowThreeFiniteEtaleTower :
    ProEtale.FiniteEtaleTower
      (Spec (.of (CoordinateRing ((basePrime p hp).localRing)))) where
  Level := AwayBelowThreeCompactOpenLevel p hp
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  levelDirected := inferInstance
  obj U := awayBelowThreeLevelScheme p hp hp5 U
  toBase U := awayCompactOpenOriginalQuotientBase p hp hp5 U.val U.property
  toBase_etale U :=
    (awayCompactOpenOriginalQuotientBase_finiteEtale_surjective p hp hp5 U.val U.property).2.1
  toBase_surjective U :=
    (awayCompactOpenOriginalQuotientBase_finiteEtale_surjective p hp hp5 U.val U.property).2.2
  transition h := awayBelowThreeLevelTransition p hp hp5 h
  transition_surjective h :=
    (awayBelowThreeLevelTransition_finiteEtale_surjective p hp hp5 h).2.2
  transition_over h := awayBelowThreeLevelTransition_base p hp hp5 h
  transition_id U := awayBelowThreeLevelTransition_refl p hp hp5 U
  transition_comp h h' := awayBelowThreeLevelTransition_comp p hp hp5 h h'

theorem awayBelowThreeFiniteEtaleTower_transition_finite
    {U V : AwayBelowThreeCompactOpenLevel p hp} (h : U ≤ V) :
    IsFinite ((awayBelowThreeFiniteEtaleTower p hp hp5).transition h) :=
  (awayBelowThreeLevelTransition_finiteEtale_surjective p hp hp5 h).1

instance awayBelowThreeFiniteEtaleTower_stageAffine
    (U : (awayBelowThreeFiniteEtaleTower p hp hp5).Level) :
    IsAffine ((awayBelowThreeFiniteEtaleTower p hp hp5).obj U) := by
  let b := awayCompactOpenOriginalQuotientBase p hp hp5 U.val U.property
  letI : IsFinite b :=
    (awayCompactOpenOriginalQuotientBase_finiteEtale_surjective p hp hp5 U.val U.property).1
  exact isAffine_of_isAffineHom b

def awayBelowThreeFiniteEtaleTowerDiagramIso :
    (awayBelowThreeFiniteEtaleTower p hp hp5).diagram ≅
      awayBelowThreeQuotientDiagram p hp hp5 :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V f
    simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    rfl)
end VasiuICM
#print axioms VasiuICM.awayBelowThreeFiniteEtaleTower
#print axioms VasiuICM.awayBelowThreeFiniteEtaleTower_transition_finite
#print axioms VasiuICM.awayBelowThreeFiniteEtaleTowerDiagramIso
