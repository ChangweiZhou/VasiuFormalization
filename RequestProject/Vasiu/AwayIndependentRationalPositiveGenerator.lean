import RequestProject.Vasiu.AwayIndependentRationalCyclicGenerator
import RequestProject.Vasiu.AwayIndependentRationalIntegralLimitAction

/-! Positive generators, including degree one, over the independently fixed
arithmetic generic ground. The maps are native rational moduli maps. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayIndependentRationalLimitProjection_over (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalLimitProjection p i ≫ (awayIndependentRationalStage p i).baseMap =
      awayIndependentRationalLimitBase p hp hp5 := by
  let i3 := originalIndexToAwayNumerical p hp hp5
    (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)
  have hi : i3 ≤ i := i.three_dvd
  change _ = awayIndependentRationalLimitProjection p i3 ≫ (awayIndependentRationalStage p i3).baseMap
  rw [← originalPrescribedDrinfeldTransitionMap_over ℚ
    (show i3.toRational.val ≤ i.toRational.val from hi) i3.three_dvd
    (awayIndependentRationalStage p i3) (awayIndependentRationalStage p i), ← Category.assoc]
  change (awayIndependentRationalLimitProjection p i ≫ awayIndependentRationalTransition p hi) ≫ _ = _
  rw [awayIndependentRationalLimitProjection_compat]

theorem awayIndependentRationalCyclicLimitMap_ground
    (d : ℕ) (hd : 2 ≤ d) (hdp : Nat.Coprime d p) :
    awayIndependentRationalCyclicLimitMap p d hd hdp ≫
      awayIndependentRationalGenericStructure p hp hp5 =
      awayIndependentRationalGenericStructure p hp hp5 := by
  let i := originalIndexToAwayNumerical p hp hp5
    (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)
  let j := awayRationalDegreeRaise p d hd hdp i
  change awayIndependentRationalCyclicLimitMap p d hd hdp ≫
      awayIndependentRationalLimitProjection p i ≫ (awayIndependentRationalStage p i).baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (CoordinateRing ℚ))) ≫ ratToGenericBase p hp = _
  rw [← Category.assoc, awayIndependentRationalCyclicLimitMap_projection]
  have hg := originalCyclicRaisedStageMap_ground ℚ d hd (awayRationalDegreeUnit d hd) i.toRational
  have hh := congrArg (fun f => awayIndependentRationalLimitProjection p j ≫ f ≫ ratToGenericBase p hp) hg
  simp only [Category.assoc] at hh
  rw [Category.assoc]
  change awayIndependentRationalLimitProjection p j ≫
    originalCyclicRaisedStageMap ℚ d hd (awayRationalDegreeUnit d hd) i.toRational ≫
    (awayIndependentRationalStage p i).baseMap ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (CoordinateRing ℚ))) ≫ ratToGenericBase p hp = _
  rw [hh]
  change awayIndependentRationalLimitProjection p j ≫ (awayIndependentRationalStage p j).baseMap ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (CoordinateRing ℚ))) ≫ ratToGenericBase p hp = _
  rw [← Category.assoc, awayIndependentRationalLimitProjection_over p hp hp5 j]
  rfl

/-- Native positive scheme isomorphism; degree one is literally identity. -/
def awayIndependentRationalPositiveLimitIso
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    awayIndependentRationalLimitScheme p ≅ awayIndependentRationalLimitScheme p :=
  if h : d = 1 then Iso.refl _ else
    awayIndependentRationalCyclicLimitIso p d (by omega) hdp

@[simp] theorem awayIndependentRationalPositiveLimitIso_one :
    awayIndependentRationalPositiveLimitIso p 1 (by decide) (Nat.coprime_one_left p) = Iso.refl _ := by
  simp only [awayIndependentRationalPositiveLimitIso, dite_true]

theorem awayIndependentRationalPositiveLimitIso_ground
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    (awayIndependentRationalPositiveLimitIso p d hd hdp).hom ≫
      awayIndependentRationalGenericStructure p hp hp5 =
      awayIndependentRationalGenericStructure p hp hp5 := by
  by_cases h : d = 1
  · simp only [awayIndependentRationalPositiveLimitIso, h, dite_true, Iso.refl_hom, Category.id_comp]
  · simp only [awayIndependentRationalPositiveLimitIso, h, dite_false,
      awayIndependentRationalCyclicLimitIso_hom]
    exact awayIndependentRationalCyclicLimitMap_ground p hp hp5 d (by omega) hdp

def awayIndependentRationalPositiveLimitAut
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    Aut (Over.mk (awayIndependentRationalGenericStructure p hp hp5)) :=
  Aut.of <| Over.isoMk (f := Over.mk (awayIndependentRationalGenericStructure p hp hp5))
    (g := Over.mk (awayIndependentRationalGenericStructure p hp hp5))
    (awayIndependentRationalPositiveLimitIso p d hd hdp)
    (awayIndependentRationalPositiveLimitIso_ground p hp hp5 d hd hdp)

@[simp] theorem awayIndependentRationalPositiveLimitAut_hom
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    (awayIndependentRationalPositiveLimitAut p hp hp5 d hd hdp).asIso.hom.left =
      (awayIndependentRationalPositiveLimitIso p d hd hdp).hom := rfl
end VasiuICM
#print axioms VasiuICM.awayIndependentRationalPositiveLimitIso
#print axioms VasiuICM.awayIndependentRationalPositiveLimitAut
