import RequestProject.Vasiu.NativeMinimalDiscriminantScaling

/-! The exact coefficient-divisibility obstruction for a minimal short equation.
No torsion hypothesis or good-reduction conclusion is supplied or inferred. -/
noncomputable section
namespace VasiuICM
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]

def shortCoefficientScaling (π : R) (hπ : algebraMap R K π ≠ 0) :
    WeierstrassCurve.VariableChange K :=
  ⟨Units.mk0 (algebraMap R K π) hπ, 0, 0, 0⟩

/-- Dividing the short coefficients by π⁴ and π⁶ produces an actual integral
variable change, with all five coefficient lifts exhibited. -/
theorem shortCoefficientScaling_isIntegral (W : WeierstrassCurve R)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (π : R) (hπ : algebraMap R K π ≠ 0)
    (h₄ : π ^ 4 ∣ W.a₄) (h₆ : π ^ 6 ∣ W.a₆) :
    WeierstrassCurve.IsIntegral R (shortCoefficientScaling π hπ • W.baseChange K) := by
  obtain ⟨a, ha⟩ := h₄
  obtain ⟨b, hb⟩ := h₆
  apply WeierstrassCurve.isIntegral_of_exists_lift R
  · refine ⟨0, ?_⟩
    simp [shortCoefficientScaling, WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange, h₁]
  · refine ⟨0, ?_⟩
    simp [shortCoefficientScaling, WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange, h₁, h₂]
  · refine ⟨0, ?_⟩
    simp [shortCoefficientScaling, WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange, h₁, h₃]
  · refine ⟨a, ?_⟩
    simp [shortCoefficientScaling, WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange, ha,
      inv_pow, ← mul_assoc, hπ]
  · refine ⟨b, ?_⟩
    simp [shortCoefficientScaling, WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange, hb,
      inv_pow, ← mul_assoc, hπ]

variable (R) [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- A minimal nonsingular short equation cannot have both short coefficients
weighted-divisible by any nonzero element of the maximal ideal. -/
theorem nativeMinimal_short_not_weighted_divisible (W : WeierstrassCurve R)
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (hΔ : (W.baseChange K).Δ ≠ 0)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (π : R) (hπ : π ≠ 0) (hπm : π ∈ IsLocalRing.maximalIdeal R) :
    ¬ (π ^ 4 ∣ W.a₄ ∧ π ^ 6 ∣ W.a₆) := by
  rintro ⟨h₄, h₆⟩
  have hπK : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ
  have hlt : valuation K (maximalIdeal R) (algebraMap R K π) < 1 :=
    (valuation_lt_one_iff_mem (maximalIdeal R) π).mpr hπm
  exact nativeMinimal_not_integral_of_scaling_lt_one R (W.baseChange K) hΔ
    (shortCoefficientScaling π hπK) hlt
    (shortCoefficientScaling_isIntegral W h₁ h₂ h₃ π hπK h₄ h₆)

#print axioms shortCoefficientScaling_isIntegral
#print axioms nativeMinimal_short_not_weighted_divisible
end VasiuICM
