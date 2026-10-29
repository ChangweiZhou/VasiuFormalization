import RequestProject.Vasiu.ActualModularCoverSwapSelfMap
import RequestProject.Vasiu.CanonicalModelHeckeNormalizedSelfMap

/-! Genuine single S self-correspondence at exact production level three.
Its algebraic map and square are produced. This is not an all-level Hecke
tower, a D action on the unmodified comparison, or reciprocity. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularActualGenericBoundary
open ModularCurveLiteralSemantics StandardModularPeriodUniformization
open StandardModularExactGenericPackage

 def actualModularCoverSwapHecke (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    CanonicalModelHeckeEquivariance
      (actualModularBoundary (exactModularGenericPackage p hp hp5))
      (actualModularCoverComplexIndex p hp hp5)
      (actualModularCoverAlgebraicUniformization p hp hp5) adelicSwapPoint.val := by
  classical
  let hw := actualModularCoverSwapSelfMap p hp hp5
  let f := Classical.choose hw
  have hf := (Classical.choose_spec hw).1
  have hs := (Classical.choose_spec hw).2
  exact CanonicalModelHeckeEquivariance.ofNormalizedSelfMap
    (actualModularCoverAlgebraicUniformization p hp hp5) adelicSwapPoint.val
    (actualModularCoverLevel_conjugate_swap p hp hp5) f hf
    (fun x => Subtype.ext (hs x))

end VasiuICM.StandardModularActualGenericBoundary
#print axioms VasiuICM.StandardModularActualGenericBoundary.actualModularCoverSwapHecke
