import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! Unit c4 proves native minimality of an actual integral model. This uses
all integral variable changes and their literal invariant transformation laws. -/
namespace VasiuICM
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem nativeIntegral_unit_cFour_isMinimal (W : WeierstrassCurve R)
    (hc : IsUnit W.c₄) : WeierstrassCurve.IsMinimal R (W.baseChange K) := by
  let p := IsDiscreteValuationRing.maximalIdeal R
  let v := valuation K p
  letI : WeierstrassCurve.IsIntegral R (W.baseChange K) := ⟨⟨W, rfl⟩⟩
  have hvc : v (W.baseChange K).c₄ = 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
    change valuation K p (algebraMap R K W.c₄) = 1
    rw [valuation_of_algebraMap, intValuation_eq_one_iff]
    intro hm
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hm hc)
  have hbound (C : WeierstrassCurve.VariableChange K)
      (hC : WeierstrassCurve.IsIntegral R (C • W.baseChange K)) :
      v (C • W.baseChange K).Δ ≤ v (W.baseChange K).Δ := by
    obtain ⟨V, hV⟩ := hC.integral
    have hle : v (C • W.baseChange K).c₄ ≤ 1 := by
      rw [hV, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      exact valuation_le_one p V.c₄
    have hp : ((v (C.u : K))⁻¹) ^ 4 ≤ 1 := by
      simpa only [WeierstrassCurve.variableChange_c₄, map_mul, map_pow,
        Units.val_inv_eq_inv_val, map_inv₀, hvc, mul_one] using hle
    have hu : (v (C.u : K))⁻¹ ≤ 1 := by
      by_contra hn
      exact (not_lt_of_ge hp) (one_lt_pow₀ (lt_of_not_ge hn) (by decide : (4 : ℕ) ≠ 0))
    have hp12 : ((v (C.u : K))⁻¹) ^ 12 ≤ 1 := pow_le_one₀ (show (0 : WithZero (Multiplicative ℤ)) ≤ (v (C.u : K))⁻¹ from bot_le) hu
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow,
      Units.val_inv_eq_inv_val, map_inv₀]
    simpa only [one_mul] using! mul_le_mul_of_nonneg_right hp12 (show (0 : WithZero (Multiplicative ℤ)) ≤ v (W.baseChange K).Δ from bot_le)
  constructor
  refine ⟨?_, ?_⟩
  · simpa only [one_smul] using! (inferInstance : WeierstrassCurve.IsIntegral R (W.baseChange K))
  · intro C hC _
    letI := hC
    change (WeierstrassCurve.valuation_Δ_aux R (C • W.baseChange K) : WithZero (Multiplicative ℤ)) ≤
      (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W.baseChange K) : WithZero (Multiplicative ℤ))
    simpa only [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] using! hbound C hC

#print axioms nativeIntegral_unit_cFour_isMinimal
end VasiuICM
