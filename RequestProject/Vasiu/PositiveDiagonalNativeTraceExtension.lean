import RequestProject.Vasiu.NativeCubicFunctionFieldCoordinateExtension
import RequestProject.Vasiu.PositiveDiagonalNativeTraceEquation

/-! Conditional only on the positive degree: actual function-field equation is
consumed from its producer, not supplied as an assumption. This constructs an
original over-C scheme morphism with exact generic trace formula. Pointedness,
pointwise period comparison everywhere, degree and kernel remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance positiveDiagonalTraceExtensionElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
local instance positiveDiagonalTraceExtensionIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)
variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)

theorem positiveDiagonalNativeTrace_affineEquation :
    ((model (positiveDiagonalPeriodHodge J d hd)).map
      (nativeFunctionFieldConstant (model J))).toAffine.Equation
      (periodNativeScaledTraceX J d (fun k : Fin d => (k.val : ℂ)/(d : ℂ)))
      (periodNativeScaledTraceY J d (fun k : Fin d => (k.val : ℂ)/(d : ℂ))) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  -- Mathlib v4.31: `map_zero` no longer fires through this ring homomorphism by itself.
  have h0 : nativeFunctionFieldConstant (model J) 0 = 0 := map_zero _
  simp only [model] at h0
  simpa only [model, WeierstrassCurve.map, map_zero, h0, zero_mul, add_zero] using!
    positiveDiagonalNativeTrace_equation J d hd

def positiveDiagonalNativeTraceGenericMap :
    Spec (projectiveScheme (model J)).functionField ⟶
      projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)) :=
  nativeFunctionFieldCoordinateGenericMap (model J)
    (model (positiveDiagonalPeriodHodge J d hd))
    (periodNativeScaledTraceX J d (fun k : Fin d => (k.val : ℂ)/(d : ℂ)))
    (periodNativeScaledTraceY J d (fun k : Fin d => (k.val : ℂ)/(d : ℂ)))
    (positiveDiagonalNativeTrace_affineEquation J d hd)

theorem exists_positiveDiagonalNativeTraceExtension :
    ∃ g : projectiveScheme (model J) ⟶
        projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)),
      g ≫ structureMorphism (model (positiveDiagonalPeriodHodge J d hd)) =
        structureMorphism (model J) ∧
      nativeTraceGenericPointMap (model J) ≫ g = positiveDiagonalNativeTraceGenericMap J d hd :=
  exists_nativeFunctionFieldCoordinateExtension (model J)
    (model (positiveDiagonalPeriodHodge J d hd))
    (periodNativeScaledTraceX J d (fun k : Fin d => (k.val : ℂ)/(d : ℂ)))
    (periodNativeScaledTraceY J d (fun k : Fin d => (k.val : ℂ)/(d : ℂ)))
    (positiveDiagonalNativeTrace_affineEquation J d hd)

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalNativeTrace_affineEquation
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_positiveDiagonalNativeTraceExtension
