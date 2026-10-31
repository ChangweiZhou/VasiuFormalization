import RequestProject.Vasiu.AwayRationalPrescribedIndexComparison
import RequestProject.Vasiu.AwayRationalPrescribedOverLimit
import Mathlib.CategoryTheory.Limits.Final

/-! Exact colimit reindexing from the original numerical-level presentation to
the independently indexed prime-to-p rational moduli scheme. No generic fibre
or integral model is used to define the independent target. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance originalNumericalIndexIsEquivalence :
    (awayOriginalNumericalIndexFunctor p hp hp5).IsEquivalence := by
  change (awayRationalOriginalIndexOrderIso p hp hp5).equivalence.functor.IsEquivalence
  infer_instance

local instance originalNumericalIndexFinal :
    (awayOriginalNumericalIndexFunctor p hp hp5).Final := by infer_instance

/-- A genuine categorical colimit equivalence; its hom is colimit.pre. -/
def awayIndependentRationalColimitReindexIso :
    colimit (awayIndependentRationalRingDiagram p) ≅
      awayRationalPrescribedLimitRing p hp :=
  Functor.Final.colimitIso (awayOriginalNumericalIndexFunctor p hp hp5)
    (awayRationalPrescribedRingDiagram p hp)

@[reassoc] theorem awayIndependentRationalColimitReindexIso_ι (i : AwayRationalDrinfeldIndex p) :
    colimit.ι (awayIndependentRationalRingDiagram p) i ≫
      (awayIndependentRationalColimitReindexIso p hp hp5).hom =
    colimit.ι (awayRationalPrescribedRingDiagram p hp) (i.toOriginal hp) :=
  Functor.Final.ι_colimitIso_hom (awayOriginalNumericalIndexFunctor p hp hp5)
    (awayRationalPrescribedRingDiagram p hp) i

/-- Contravariant Spec of the genuine colimit equivalence. -/
def awayIndependentRationalLimitReindexIso :
    awayRationalPrescribedLimitScheme p hp ≅ awayIndependentRationalLimitScheme p :=
  Scheme.Spec.mapIso (awayIndependentRationalColimitReindexIso p hp hp5).op

def awayIndependentRationalLimitProjection (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalLimitScheme p ⟶ Spec ((awayIndependentRationalRingDiagram p).obj i) :=
  Spec.map (colimit.ι (awayIndependentRationalRingDiagram p) i)

@[reassoc] theorem awayIndependentRationalLimitReindexIso_projection
    (i : AwayRationalDrinfeldIndex p) :
    (awayIndependentRationalLimitReindexIso p hp hp5).hom ≫
      awayIndependentRationalLimitProjection p i =
    awayRationalPrescribedLimitProjection p hp (i.toOriginal hp) := by
  change Spec.map (awayIndependentRationalColimitReindexIso p hp hp5).hom ≫
    Spec.map (colimit.ι (awayIndependentRationalRingDiagram p) i) = _
  rw [← Spec.map_comp, awayIndependentRationalColimitReindexIso_ι]
  rfl

@[reassoc] theorem awayIndependentRationalLimitReindexIso_projection_original
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    (awayIndependentRationalLimitReindexIso p hp hp5).hom ≫
      awayIndependentRationalLimitProjection p (originalIndexToAwayNumerical p hp hp5 i) =
    awayRationalPrescribedLimitProjection p hp i := by
  exact awayIndependentRationalLimitReindexIso_projection p hp hp5
    (originalIndexToAwayNumerical p hp hp5 i)

@[reassoc] theorem awayIndependentRationalLimitReindexIso_inv_projection
    (i : AwayRationalDrinfeldIndex p) :
    (awayIndependentRationalLimitReindexIso p hp hp5).inv ≫
      awayRationalPrescribedLimitProjection p hp (i.toOriginal hp) =
    awayIndependentRationalLimitProjection p i := by
  rw [← awayIndependentRationalLimitReindexIso_projection p hp hp5 i,
    Iso.inv_hom_id_assoc]

/-- The independent numerical level-three coefficient projection. Its source
is the independent numerical Spec-colimit, not the reindexed presentation. -/
def awayIndependentRationalLimitBase :
    awayIndependentRationalLimitScheme p ⟶ Spec (.of (CoordinateRing ℚ)) :=
  awayIndependentRationalLimitProjection p
    (originalIndexToAwayNumerical p hp hp5 (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)) ≫
      (originalPrescribedDrinfeldAlgebra ℚ
        ((originalIndexToAwayNumerical p hp hp5
          (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).toRational).val
        ((originalIndexToAwayNumerical p hp hp5
          (originalUnitDrinfeldLevelThree (basePrime p hp).localRing)).toRational).property).baseMap

@[reassoc] theorem awayIndependentRationalLimitReindexIso_over :
    (awayIndependentRationalLimitReindexIso p hp hp5).hom ≫
      awayIndependentRationalLimitBase p hp hp5 = awayRationalPrescribedLimitBase p hp := by
  rw [awayIndependentRationalLimitBase, ← Category.assoc,
    awayIndependentRationalLimitReindexIso_projection_original]
  rfl
end VasiuICM
#print axioms VasiuICM.awayIndependentRationalColimitReindexIso
#print axioms VasiuICM.awayIndependentRationalLimitReindexIso
#print axioms VasiuICM.awayIndependentRationalLimitReindexIso_projection
#print axioms VasiuICM.awayIndependentRationalLimitReindexIso_projection_original
#print axioms VasiuICM.awayIndependentRationalLimitReindexIso_over
