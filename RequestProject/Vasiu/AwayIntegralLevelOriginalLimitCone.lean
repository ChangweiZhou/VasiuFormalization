import RequestProject.Vasiu.AwayIntegralLevelOriginalStageMaps

/-! The original integral action's produced stage maps form a cone on the
SAME original affine-limit apex and SAME original divisibility diagram. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))

def awayIntegralLevelOriginalLimitLeg
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :=
  originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i ≫
    awayIntegralLevelOriginalStageMap p hp hp5 g i

theorem awayIntegralLevelOriginalLimitLeg_compat
    {i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)} (h : i ≤ j) :
    awayIntegralLevelOriginalLimitLeg p hp hp5 g j ≫
      originalPrescribedDrinfeldTransitionMap ((basePrime p hp).localRing)
        (show i.val ≤ j.val from h) i.property
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) j.val j.property) =
      awayIntegralLevelOriginalLimitLeg p hp hp5 g i := by
  rw [awayIntegralLevelOriginalLimitLeg,Category.assoc,
    awayIntegralLevelOriginalStageMap_compat p hp hp5 g h,
    ← Category.assoc,originalPrescribedDrinfeldLimitProjection_compat ((basePrime p hp).localRing) h]
  rfl

def awayIntegralLevelOriginalLimitCone :
    Cone (originalPrescribedDrinfeldDiagram ((basePrime p hp).localRing)) where
  pt := originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing)
  π := {
    app := fun i => awayIntegralLevelOriginalLimitLeg p hp hp5 g i.unop
    naturality := by
      intro i j f
      change awayIntegralLevelOriginalLimitLeg p hp hp5 g j.unop =
        awayIntegralLevelOriginalLimitLeg p hp hp5 g i.unop ≫
          (originalPrescribedDrinfeldDiagram ((basePrime p hp).localRing)).map f
      have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
      rw [hf,originalPrescribedDrinfeldDiagram_map]
      exact (awayIntegralLevelOriginalLimitLeg_compat p hp hp5 g (leOfHom f.unop)).symm }

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalLimitLeg_compat
#print axioms VasiuICM.awayIntegralLevelOriginalLimitCone
