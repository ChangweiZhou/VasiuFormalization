import RequestProject.Vasiu.NativeMinimalDiscriminantScaling
import RequestProject.Vasiu.IntegralShortNormalFormDiscriminant

/-! Minimality is preserved by the actual integral short normalization.
The proof compares all integral variable changes; discriminant equality alone
is not silently substituted for the definition of minimality. -/
namespace VasiuICM
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An integral change preserving the discriminant of a minimal equation is
again minimal, by composing every candidate change with the given one. -/
theorem nativeMinimal_variableChange_of_discriminant_eq
    (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange K) [IsIntegral R (C • W)]
    (hΔ : (C • W).Δ = W.Δ) : IsMinimal R (C • W) := by
  constructor
  refine ⟨by simpa only [one_smul] using! (inferInstance : IsIntegral R (C • W)), ?_⟩
  intro D hD _
  letI : IsIntegral R (D • (C • W)) := hD
  letI : IsIntegral R ((D * C) • W) := by
    simpa only [mul_smul] using! hD
  have hbound := nativeMinimal_discriminant_valuation_le R W (D * C)
  change (valuation_Δ_aux R (D • (C • W)) : WithZero (Multiplicative ℤ)) ≤
    (valuation_Δ_aux R ((1 : VariableChange K) • (C • W)) : WithZero (Multiplicative ℤ))
  simpa only [one_smul, valuation_Δ_aux_eq_of_isIntegral, mul_smul, hΔ] using! hbound

/-- The preceding receiver applies to coefficient-ring changes before the
actual fraction-field base change. -/
theorem nativeMinimal_integral_variableChange_of_discriminant_eq
    (W : WeierstrassCurve R) [IsMinimal R (W.baseChange K)]
    (C : VariableChange R) (hΔ : (C • W).Δ = W.Δ) :
    IsMinimal R ((C • W).baseChange K) := by
  let C' := C.map (algebraMap R K)
  have heq : C' • W.baseChange K = (C • W).baseChange K :=
    map_variableChange W C (algebraMap R K)
  letI : IsIntegral R (C' • W.baseChange K) := ⟨⟨C • W, heq⟩⟩
  have hd : (C' • W.baseChange K).Δ = (W.baseChange K).Δ := by
    rw [heq]
    simp only [WeierstrassCurve.baseChange, map_Δ, hΔ]
  have h := nativeMinimal_variableChange_of_discriminant_eq R (W.baseChange K) C' hd
  rwa [heq] at h

theorem nativeMinimal_integralShortNormalForm
    [Invertible (2 : R)] [Invertible (3 : R)]
    (W : WeierstrassCurve R) [IsMinimal R (W.baseChange K)] :
    IsMinimal R ((W.toShortNF • W).baseChange K) :=
  nativeMinimal_integral_variableChange_of_discriminant_eq R W W.toShortNF
    (integralShortNormalForm_discriminant W)

#print axioms nativeMinimal_variableChange_of_discriminant_eq
#print axioms nativeMinimal_integral_variableChange_of_discriminant_eq
#print axioms nativeMinimal_integralShortNormalForm
end VasiuICM
