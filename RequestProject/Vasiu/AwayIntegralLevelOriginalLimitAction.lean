import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitLaws
import RequestProject.Vasiu.GroundAutomorphismActionOfContravariantMaps

/-! The ORIGINAL represented away-integral GL2 subgroup acts by actual
automorphisms of the SAME original limit over its ORIGINAL ground. The inverse
residue convention is built into the produced maps. This is not the full
nonintegral adelic group, and no topological continuity is claimed here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

def awayIntegralLevelOriginalLimitAction :
    generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) →*
      Aut (Over.mk (originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
          (CoordinateRing ((basePrime p hp).localRing)))))) :=
  groundActionOfContravariantMaps _ (awayIntegralLevelOriginalLimitMap p hp hp5)
    (awayIntegralLevelOriginalLimitMap_one p hp hp5)
    (awayIntegralLevelOriginalLimitMap_mul p hp hp5)
    (awayIntegralLevelOriginalLimitMap_ground p hp hp5)

@[simp] theorem awayIntegralLevelOriginalLimitAction_hom
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    (awayIntegralLevelOriginalLimitAction p hp hp5 g).asIso.hom.left =
      awayIntegralLevelOriginalLimitMap p hp hp5 g := rfl

@[simp] theorem awayIntegralLevelOriginalLimitAction_inv
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    (awayIntegralLevelOriginalLimitAction p hp hp5 g).asIso.inv.left =
      awayIntegralLevelOriginalLimitMap p hp hp5 g⁻¹ := rfl

@[reassoc] theorem awayIntegralLevelOriginalLimitAction_projection
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    (awayIntegralLevelOriginalLimitAction p hp hp5 g).asIso.hom.left ≫
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i =
      awayIntegralLevelOriginalLimitLeg p hp hp5 g i :=
  awayIntegralLevelOriginalLimitMap_projection p hp hp5 g i

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalLimitAction
#print axioms VasiuICM.awayIntegralLevelOriginalLimitAction_projection
