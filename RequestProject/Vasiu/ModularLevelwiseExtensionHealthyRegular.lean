import RequestProject.Vasiu.ModularLevelwiseExtensionNormal
import RequestProject.Conditional.HealthyRegularScheme

/-!
# The level-wise extension clause of the modular tower, for healthy regular test schemes

`modularLevelwiseExtension_healthyRegular` proves `ModularLevelwiseExtension p hp hp5 T` for every
test class `T` of Vasiu's healthy regular schemes. Only regularity, normality and flatness are used,
not the extension of abelian schemes. Faltings' theorem is still needed to know that smooth schemes
are healthy, that is, to *form* the test class `ICMGeometry.healthyRegularTestClass`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace VasiuICM

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree ICMGeometry FiniteLevel FullHeckeICM

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- The level-wise extension clause for Vasiu's healthy regular schemes [Va3, 3.2.1 2)]. -/
theorem modularLevelwiseExtension_healthyRegular
    (T : HealthyRegularTestClass ((basePrime p hp).localRing))
    (hT : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme ((basePrime p hp).localRing)),
      T.IsHealthyRegular fY → IsHealthyRegular fY) :
    ModularLevelwiseExtension p hp hp5 T :=
  modularLevelwiseExtension_of_normal p hp hp5 T (fun fY h => (hT fY h).1.1)
    (fun fY h => (hT fY h).2.2.1) (fun fY h => (hT fY h).2.1)

end VasiuICM
#print axioms VasiuICM.modularLevelwiseExtension_healthyRegular
