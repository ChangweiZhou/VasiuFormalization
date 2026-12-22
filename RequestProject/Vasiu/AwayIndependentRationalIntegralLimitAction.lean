import RequestProject.Vasiu.AwayIndependentRationalIntegralStageAction
import RequestProject.Vasiu.AwayIndependentRationalLimitReindexIso
import RequestProject.Vasiu.StandardModularArithmeticGenericCarrier
import RequestProject.Vasiu.GroundAutomorphismActionOfContravariantMaps

/-! Direct action on the independent rational Spec-colimit, obtained from its
own rational finite moduli action. It is NOT conjugated from the integral action. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime)

 def awayIndependentRationalIntegralDiagramMap
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIndependentRationalRingDiagram p ⟶ awayIndependentRationalRingDiagram p where
  app i := Spec.preimage (awayIndependentRationalIntegralStageMap p hp g i)
  naturality {i j} h := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Spec.map_preimage]
    exact awayIndependentRationalIntegralStageMap_compat p hp g (leOfHom h)

 theorem awayIndependentRationalIntegralDiagramMap_one :
    awayIndependentRationalIntegralDiagramMap p hp 1 = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  apply Spec.map_injective
  simp only [awayIndependentRationalIntegralDiagramMap, Spec.map_preimage,
    awayIndependentRationalIntegralStageMap_one, NatTrans.id_app, Spec.map_id]

 theorem awayIndependentRationalIntegralDiagramMap_mul
    (g h : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIndependentRationalIntegralDiagramMap p hp (g*h) =
      awayIndependentRationalIntegralDiagramMap p hp g ≫
        awayIndependentRationalIntegralDiagramMap p hp h := by
  apply NatTrans.ext
  funext i
  apply Spec.map_injective
  simp only [awayIndependentRationalIntegralDiagramMap, NatTrans.comp_app,
    Spec.map_comp, Spec.map_preimage]
  exact awayIndependentRationalIntegralStageMap_mul p hp g h i

 def awayIndependentRationalIntegralLimitMap
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIndependentRationalLimitScheme p ⟶ awayIndependentRationalLimitScheme p :=
  Spec.map (colim.map (awayIndependentRationalIntegralDiagramMap p hp g))

@[reassoc] theorem awayIndependentRationalIntegralLimitMap_projection
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalIntegralLimitMap p hp g ≫
      awayIndependentRationalLimitProjection p i =
    awayIndependentRationalLimitProjection p i ≫ awayIndependentRationalIntegralStageMap p hp g i := by
  unfold awayIndependentRationalIntegralLimitMap awayIndependentRationalLimitProjection
  rw [← Spec.map_comp, colimit.ι_map, Spec.map_comp]
  rw [show (awayIndependentRationalIntegralDiagramMap p hp g).app i =
    Spec.preimage (awayIndependentRationalIntegralStageMap p hp g i) from rfl,
    Spec.map_preimage]

 theorem awayIndependentRationalIntegralLimitMap_one :
    awayIndependentRationalIntegralLimitMap p hp 1 = 𝟙 _ := by
  unfold awayIndependentRationalIntegralLimitMap
  rw [awayIndependentRationalIntegralDiagramMap_one, colim.map_id]
  exact Scheme.Spec.map_id _

 theorem awayIndependentRationalIntegralLimitMap_mul
    (g h : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIndependentRationalIntegralLimitMap p hp (g*h) =
      awayIndependentRationalIntegralLimitMap p hp h ≫ awayIndependentRationalIntegralLimitMap p hp g := by
  simp only [awayIndependentRationalIntegralLimitMap,
    awayIndependentRationalIntegralDiagramMap_mul, Functor.map_comp, Spec.map_comp]

variable (hp5 : 5 ≤ p)
 def awayIndependentRationalGenericStructure :
    awayIndependentRationalLimitScheme p ⟶ ICMGeometry.genericBase (basePrime p hp).localRing :=
  awayIndependentRationalLimitBase p hp hp5 ≫ fixedGenericStructureMorphism p hp

 theorem awayIndependentRationalIntegralLimitMap_ground
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIndependentRationalIntegralLimitMap p hp g ≫ awayIndependentRationalGenericStructure p hp hp5 =
      awayIndependentRationalGenericStructure p hp hp5 := by
  let i := originalIndexToAwayNumerical p hp hp5
    (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)
  change awayIndependentRationalIntegralLimitMap p hp g ≫
      awayIndependentRationalLimitProjection p i ≫
      (originalPrescribedDrinfeldAlgebra ℚ i.toRational.val i.toRational.property).baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (CoordinateRing ℚ))) ≫ ratToGenericBase p hp = _
  rw [← Category.assoc, awayIndependentRationalIntegralLimitMap_projection]
  simpa only [Category.assoc] using!
    congrArg (fun k => awayIndependentRationalLimitProjection p i ≫ k ≫ ratToGenericBase p hp)
      (awayIndependentRationalIntegralStageMap_ground p hp g i)

/-- Genuine independently constructed integral-subgroup action only.
Compatibility with the original action and the nonintegral full action are separate. -/
def awayIndependentRationalIntegralLimitAction :
    generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) →*
      Aut (Over.mk (awayIndependentRationalGenericStructure p hp hp5)) :=
  groundActionOfContravariantMaps _ (awayIndependentRationalIntegralLimitMap p hp)
    (awayIndependentRationalIntegralLimitMap_one p hp)
    (awayIndependentRationalIntegralLimitMap_mul p hp)
    (awayIndependentRationalIntegralLimitMap_ground p hp hp5)
end VasiuICM
#print axioms VasiuICM.awayIndependentRationalIntegralLimitMap_projection
#print axioms VasiuICM.awayIndependentRationalIntegralLimitAction
