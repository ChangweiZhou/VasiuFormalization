import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitCone

/-! An actual morphism of the SAME original limit for every original
represented integral element. Only the original ground is fixed; no old
coordinate linearity, inverse or action law is assumed here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))

def awayIntegralLevelOriginalLimitMap :
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶
      originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) :=
  (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).lift
    (awayIntegralLevelOriginalLimitCone p hp hp5 g)

@[reassoc] theorem awayIntegralLevelOriginalLimitMap_projection
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayIntegralLevelOriginalLimitMap p hp hp5 g ≫
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i =
      awayIntegralLevelOriginalLimitLeg p hp hp5 g i :=
  (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).fac
    (awayIntegralLevelOriginalLimitCone p hp hp5 g) (op i)

theorem awayIntegralLevelOriginalLimitMap_unique
    (f : originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶
      originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing))
    (hf : ∀ i, f ≫ originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i =
      awayIntegralLevelOriginalLimitLeg p hp hp5 g i) :
    f = awayIntegralLevelOriginalLimitMap p hp hp5 g := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).hom_ext
  intro i
  change f ≫ originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop =
    awayIntegralLevelOriginalLimitMap p hp hp5 g ≫
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop
  rw [hf,awayIntegralLevelOriginalLimitMap_projection]

theorem awayIntegralLevelOriginalLimitMap_ground :
    awayIntegralLevelOriginalLimitMap p hp hp5 g ≫
      originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
        (CoordinateRing ((basePrime p hp).localRing)))) =
    originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
        (CoordinateRing ((basePrime p hp).localRing)))) := by
  let R := (basePrime p hp).localRing
  let i := originalUnitDrinfeldLevelThree R
  let ground := Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))
  calc
    _ = (awayIntegralLevelOriginalLimitMap p hp hp5 g ≫ originalPrescribedDrinfeldLimitProjection R i) ≫
        (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫ ground := by
      simp only [R,i,ground,originalPrescribedDrinfeldLimitBase,Category.assoc]
    _ = awayIntegralLevelOriginalLimitLeg p hp hp5 g i ≫
        (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫ ground := by
      rw [awayIntegralLevelOriginalLimitMap_projection]
    _ = originalPrescribedDrinfeldLimitProjection R i ≫
        ((originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫ ground) := by
      rw [awayIntegralLevelOriginalLimitLeg,Category.assoc,awayIntegralLevelOriginalStageMap_ground]
    _ = _ := by rw [← Category.assoc,originalPrescribedDrinfeldLimitProjection_over]

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalLimitMap_projection
#print axioms VasiuICM.awayIntegralLevelOriginalLimitMap_unique
#print axioms VasiuICM.awayIntegralLevelOriginalLimitMap_ground
