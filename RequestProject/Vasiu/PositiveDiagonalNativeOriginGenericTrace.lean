import RequestProject.Vasiu.NativeCubicTraceOriginRemainderGeneric
import RequestProject.Vasiu.PeriodNativeTraceOriginSplit

/-! Actual scaled original-field trace identification at the origin. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice
open StandardModularPeriodWeierstrass WeierstrassCubic
local instance positiveDiagonalOriginGenericElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
local instance positiveDiagonalOriginGenericIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)
variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)
variable (s : OriginParameterRing (model J))
  [Nontrivial (OriginNeighborhoodRing (model J) s)]
variable (hr : ∀ k : {k : Fin d // k.val ≠ 0},
  Set.range (originNeighborhoodInclusion (model J) s ≫
    (affinePointTranslationIso (model J)
      (uniformizationAddHom J ((k.val.val:ℂ)/(d:ℂ)))).hom) ⊆
    Set.range (affineChartInclusion (model J)))

include hd in
 theorem positiveDiagonalOrigin_genericX :
    ((d : (projectiveScheme (model J)).functionField)⁻¹)^2 *
      (nativeGenericAffineEvaluation (model J) (affineX (model J)) +
        traceOriginGenericEvaluation (model J) s
          (traceOriginRemainderX (model J) s
            (fun k : {k : Fin d // k.val ≠ 0} => uniformizationAddHom J ((k.val.val:ℂ)/(d:ℂ))) hr)) =
      periodNativeScaledTraceX J d (fun k : Fin d => (k.val:ℂ)/(d:ℂ)) := by
  rw [traceOriginRemainderX_generic,← periodNativeTraceX_eq_zero_add_nonzero J d hd]
  unfold periodNativeScaledTraceX
  rw [periodNativeTrace_scalar_inverse_power]

include hd in
 theorem positiveDiagonalOrigin_genericY :
    ((d : (projectiveScheme (model J)).functionField)⁻¹)^3 *
      (nativeGenericAffineEvaluation (model J) (affineY (model J)) +
        traceOriginGenericEvaluation (model J) s
          (traceOriginRemainderY (model J) s
            (fun k : {k : Fin d // k.val ≠ 0} => uniformizationAddHom J ((k.val.val:ℂ)/(d:ℂ))) hr)) =
      periodNativeScaledTraceY J d (fun k : Fin d => (k.val:ℂ)/(d:ℂ)) := by
  rw [traceOriginRemainderY_generic,← periodNativeTraceY_eq_zero_add_nonzero J d hd]
  unfold periodNativeScaledTraceY
  rw [periodNativeTrace_scalar_inverse_power]

include hd in
 theorem positiveDiagonalOrigin_degree_ne_zero :
    (d : (projectiveScheme (model J)).functionField) ≠ 0 := by
  intro h
  have hc : nativeFunctionFieldConstant (model J) (d:ℂ) =
      nativeFunctionFieldConstant (model J) 0 := by simpa only [map_natCast,map_zero] using! h
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d:ℂ) ≠ 0)
    ((nativeFunctionFieldConstant (model J)).injective hc)

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalOrigin_genericX
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalOrigin_genericY
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalOrigin_degree_ne_zero
