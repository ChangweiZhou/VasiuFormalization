import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! Native minimality forbids an integral variable change whose scaling
parameter has positive additive valuation. Nonzero discriminant is essential.
This is not a torsion exclusion or a good-reduction theorem. -/
namespace VasiuICM
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W]

/-- Every integral variable change has discriminant valuation bounded by the
native minimal equation's valuation. -/
theorem nativeMinimal_discriminant_valuation_le (C : WeierstrassCurve.VariableChange K)
    [WeierstrassCurve.IsIntegral R (C • W)] :
    valuation K (maximalIdeal R) (C • W).Δ ≤
      valuation K (maximalIdeal R) W.Δ := by
  have h := (WeierstrassCurve.IsMinimal.val_Δ_maximal (R := R) (W := W)).le
    (show WeierstrassCurve.IsIntegral R (C • W) from inferInstance)
  change (WeierstrassCurve.valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) ≤
    (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W) : WithZero (Multiplicative ℤ)) at h
  simpa only [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] using! h

/-- In particular a nonzero-discriminant minimal equation cannot be divided
by a nonunit scaling parameter and remain integral. The translations are
arbitrary; the assertion uses the actual discriminant transformation law. -/
theorem nativeMinimal_not_integral_of_scaling_lt_one
    (hΔ : W.Δ ≠ 0) (C : WeierstrassCurve.VariableChange K)
    (hu : valuation K (maximalIdeal R) (C.u : K) < 1) :
    ¬ WeierstrassCurve.IsIntegral R (C • W) := by
  intro hC
  letI := hC
  let v := valuation K (maximalIdeal R)
  have hune : v (C.u : K) ≠ 0 := (Valuation.ne_zero_iff v).mpr C.u.ne_zero
  have hdne : v W.Δ ≠ 0 := (Valuation.ne_zero_iff v).mpr hΔ
  have hup : 0 < v (C.u : K) := bot_lt_iff_ne_bot.mpr hune
  have hdp : 0 < v W.Δ := bot_lt_iff_ne_bot.mpr hdne
  have hi : 1 < (v (C.u : K))⁻¹ := (one_lt_inv₀ hup).mpr hu
  have hp : 1 < ((v (C.u : K))⁻¹) ^ 12 := one_lt_pow₀ hi (by decide)
  have hstrict : v W.Δ < ((v (C.u : K))⁻¹) ^ 12 * v W.Δ := by
    simpa only [one_mul] using! mul_lt_mul_of_pos_right hp hdp
  have hle := nativeMinimal_discriminant_valuation_le R W C
  have htransform : v (C • W).Δ = ((v (C.u : K))⁻¹) ^ 12 * v W.Δ := by
    simp only [WeierstrassCurve.variableChange_Δ, map_mul, map_pow,
      Units.val_inv_eq_inv_val, map_inv₀]
  change v (C • W).Δ ≤ v W.Δ at hle
  rw [htransform] at hle
  exact (not_lt_of_ge hle) hstrict

#print axioms nativeMinimal_discriminant_valuation_le
#print axioms nativeMinimal_not_integral_of_scaling_lt_one
end VasiuICM
