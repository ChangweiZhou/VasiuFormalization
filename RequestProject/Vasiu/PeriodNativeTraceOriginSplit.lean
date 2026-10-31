import RequestProject.Vasiu.PeriodNativeFiniteTranslationTrace
import RequestProject.Vasiu.PositiveDiagonalPeriodNonzeroKernelTerms
import RequestProject.Vasiu.NativeCubicTraceZeroTranslation

/-! Literal zero/nonzero splitting of the ORIGINAL finite rational traces.
The leading zero summand is the native generic x/y, and all remaining
summands are exactly those regular on the constructed origin neighborhood. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice
open StandardModularPeriodWeierstrass WeierstrassCubic
local instance traceOriginSplitModelElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
local instance traceOriginSplitIntegral (J : HodgeDomain) :
    AlgebraicGeometry.IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)

 theorem periodNativeTraceX_eq_zero_add_nonzero
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    periodNativeTraceX J (fun k : Fin d => (k.val:ℂ)/(d:ℂ)) =
      nativeGenericAffineEvaluation (model J) (affineX (model J)) +
      finiteNormalizedTranslationTraceX (model J)
        (fun k : {k : Fin d // k.val ≠ 0} => uniformizationAddHom J ((k.val.val:ℂ)/(d:ℂ))) := by
  unfold periodNativeTraceX finiteNormalizedTranslationTraceX finiteTranslationTraceX
  rw [positiveDiagonalPeriod_sum_zero_nonzero d hd
      (fun k : Fin d => translatedAffineX (model J) (uniformizationAddHom J ((k.val:ℂ)/(d:ℂ)))),
    positiveDiagonalPeriod_sum_zero_nonzero d hd
      (fun k : Fin d => affinePointXOrZero (model J) (uniformizationAddHom J ((k.val:ℂ)/(d:ℂ))))]
  simp only [Nat.cast_zero,zero_div,map_zero,translatedAffineX_zero,affinePointXOrZero,zero_add]
  ring

 theorem periodNativeTraceY_eq_zero_add_nonzero
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    periodNativeTraceY J (fun k : Fin d => (k.val:ℂ)/(d:ℂ)) =
      nativeGenericAffineEvaluation (model J) (affineY (model J)) +
      finiteTranslationTraceY (model J)
        (fun k : {k : Fin d // k.val ≠ 0} => uniformizationAddHom J ((k.val.val:ℂ)/(d:ℂ))) := by
  unfold periodNativeTraceY finiteTranslationTraceY
  rw [positiveDiagonalPeriod_sum_zero_nonzero d hd
      (fun k : Fin d => translatedAffineY (model J) (uniformizationAddHom J ((k.val:ℂ)/(d:ℂ))))]
  simp only [Nat.cast_zero,zero_div,map_zero,translatedAffineY_zero]

 theorem periodNativeTrace_scalar_inverse_power (J : HodgeDomain) (d n : ℕ) :
    nativeFunctionFieldConstant (model J) ((d:ℂ)⁻¹^n) =
      ((d : (projectiveScheme (model J)).functionField)⁻¹)^n := by
  simp only [map_pow,map_inv₀,map_natCast]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeTraceX_eq_zero_add_nonzero
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeTraceY_eq_zero_add_nonzero
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeTrace_scalar_inverse_power
