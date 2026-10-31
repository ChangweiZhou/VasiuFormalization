import RequestProject.Vasiu.AwayRationalPrescribedDrinfeldDiagram

noncomputable section
open CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

def originalIndexToAwayNumerical
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) : AwayRationalDrinfeldIndex p :=
  ⟨i.val.val, i.val.two_le, i.property,
    originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val⟩

/-- Exact index equivalence, including exclusion of p-divisible levels. -/
def awayRationalOriginalIndexOrderIso : AwayRationalDrinfeldIndex p ≃o
    ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing where
  toFun := AwayRationalDrinfeldIndex.toOriginal hp
  invFun := originalIndexToAwayNumerical p hp hp5
  left_inv i := by cases i; rfl
  right_inv i := by rcases i with ⟨⟨n, hn, hu⟩, h3⟩; rfl
  map_rel_iff' := Iff.rfl

/-- Reindexing the independent rational objects does not change a single
rational prescribed algebra or its actual divisibility map. -/
def awayOriginalNumericalIndexFunctor :
    AwayRationalDrinfeldIndex p ⥤ ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing :=
  (awayRationalOriginalIndexOrderIso p hp hp5).monotone.functor

theorem awayRationalDiagram_reindex :
    awayOriginalNumericalIndexFunctor p hp hp5 ⋙ awayRationalPrescribedRingDiagram p hp =
      awayIndependentRationalRingDiagram p := by
  rfl
end VasiuICM
#print axioms VasiuICM.awayRationalOriginalIndexOrderIso
#print axioms VasiuICM.awayRationalDiagram_reindex
