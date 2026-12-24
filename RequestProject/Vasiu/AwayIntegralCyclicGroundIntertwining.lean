import RequestProject.Vasiu.AwayIntegralCyclicIntertwining
import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitAction

/-! Whole represented-integral intertwining, without a principal-three
restriction or an assertion that the diagonal normalizes the integral group. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d : ℕ) (hd : 2 ≤ d)
variable (hu : IsUnit (d : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
variable (g g' : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
variable (h : weightedDiagonalTwo d * (awayIntegralLevelMatrixHom p hp g').val.val =
  (awayIntegralLevelMatrixHom p hp g).val.val * weightedDiagonalTwo d)
local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)

include h in
theorem awayIntegralCyclic_groundIntertwining :
    (awayIntegralLevelOriginalLimitAction p hp hp5 g).asIso.trans
      (originalCyclicOutgoingLimitOverIso R d hd hu) =
    (originalCyclicOutgoingLimitOverIso R d hd hu).trans
      (awayIntegralLevelOriginalLimitAction p hp hp5 g').asIso := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact awayIntegralCyclic_intertwining p hp hp5 d hd hu g g' h

end VasiuICM
#print axioms VasiuICM.awayIntegralCyclic_groundIntertwining
