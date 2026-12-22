import RequestProject.Vasiu.ModularPrimeUnitDrinfeldIndex
import RequestProject.Vasiu.AwayPrincipalThreeCofinality

/-! The cofinal principal congruence witnesses are genuine indices of the
ORIGINAL arithmetic universal-family tower. This is an index/topology bridge,
not an adelic action or a scheme-quotient identification. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
local instance : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

theorem originalArithmeticDrinfeld_principal_cofinal (hp5 : 5 ≤ p)
    (H : FiniteLevel.CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))) :
    ∃ i : UnitDrinfeldLevel ((basePrime p hp).localRing),
      3 ∣ i.val ∧ Nat.Coprime i.val p ∧
      generalLinearTwoAwayFromPPrincipalLevel p hp i.val ≤ H.toSubgroup ∧
      generalLinearTwoAwayFromPPrincipalLevel p hp i.val ≤
        generalLinearTwoAwayFromPPrincipalLevel p hp 3 := by
  obtain ⟨c,hc,hH,hthree⟩ := awayPrincipalThree_compactOpen_cofinal p hp hp5 H
  exact ⟨arithmeticPrincipalDrinfeldLevel p hp c,hc,c.property.2,hH,hthree⟩

end VasiuICM
#print axioms VasiuICM.originalArithmeticDrinfeld_principal_cofinal
