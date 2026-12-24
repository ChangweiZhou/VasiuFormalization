import RequestProject.Vasiu.AwayIntegralCyclicDoubleCoset
import RequestProject.Vasiu.AwayIntegralLevelOriginalUnsignedSwapLimit

/-! The actual positive rational scalar word evaluates to identity.
This does not assert that arbitrary integral scalar units act trivially. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d : ℕ) (hd : 2 ≤ d)
variable (hu : IsUnit (d : CoordinateRing (ReflexPrimeDatum.localRing (basePrime p hp))))
local notation "R" => ReflexPrimeDatum.localRing (basePrime p hp)
local notation "T" => awayCyclicOriginalLimitAut p hp d hd hu
local notation "S" => awayIntegralLevelOriginalLimitAction p hp hp5 (awayIntegralLevelUnsignedSwap p hp)

theorem awayIntegralCyclic_swapInverse : S*T*S = T⁻¹ := by
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  change (S).asIso.hom.left ≫ ((T).asIso.hom.left ≫ (S).asIso.hom.left) = (T).asIso.inv.left
  rw [awayIntegralLevelOriginalLimitAction_unsignedSwap]
  rfl

theorem awayIntegralCyclic_scalarWord : T*S*T*S = 1 := by
  calc
    _ = T*(S*T*S) := by simp only [mul_assoc]
    _ = T*T⁻¹ := by rw [awayIntegralCyclic_swapInverse]
    _ = 1 := mul_inv_cancel _

end VasiuICM
#print axioms VasiuICM.awayIntegralCyclic_swapInverse
#print axioms VasiuICM.awayIntegralCyclic_scalarWord
