import RequestProject.Vasiu.NativeTangentSingularReduction
import RequestProject.Vasiu.DeuringThreeNodalValuationRelation

/-! Conditional on a chosen native three-torsion point reducing to an actual
singular point, integral tangent normalization supplies the nodal Deuring
parameters and the exact discriminant valuation relation. Existence of such a
chosen point, the quotient property, and tower iteration are not asserted. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.NativeThreeTorsionTangentNormalization
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum DeuringThreeCandidate
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
local instance nodalNormalizationDecidableEq : DecidableEq K := Classical.decEq K

theorem exists_nodal_normalization_of_singular_threeTorsion
    (W : WeierstrassCurve R) [IsMinimal R (W.baseChange K)]
    (hc : IsUnit W.c₄) (xR yR : R)
    (hP : (W.baseChange K).toAffine.Nonsingular
      (algebraMap R K xR) (algebraMap R K yR))
    (hP3 : 3 • Affine.Point.some _ _ hP = 0)
    (he : (W.map (IsLocalRing.residue R)).toAffine.Equation
      (IsLocalRing.residue R xR) (IsLocalRing.residue R yR))
    (hsing : ¬ (W.map (IsLocalRing.residue R)).toAffine.Nonsingular
      (IsLocalRing.residue R xR) (IsLocalRing.residue R yR)) :
    ∃ sR a b : R,
      integralTangentChange xR sR yR • W = sourceCurve a b ∧
      (sourceCurve a b).Δ = W.Δ ∧ (sourceCurve a b).c₄ = W.c₄ ∧
      IsMinimal R ((sourceCurve a b).baseChange K) ∧
      b ∈ IsLocalRing.maximalIdeal R ∧ IsUnit a ∧
      IsUnit (a ^ 3 - 27 * b) ∧ IsUnit (targetCurve a b).c₄ ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W.Δ) =
        (valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K (targetCurve a b).Δ)) ^ 3 := by
  obtain ⟨sR, hsR⟩ := exists_integral_tangent W xR yR hP hP3
  let V := integralTangentChange xR sR yR • W
  obtain ⟨h2, h4, h6⟩ := integralTangentChange_coefficients W xR sR yR hP hP3 hsR
  have hv : V = sourceCurve V.a₁ V.a₃ := by
    ext <;> simp [V, sourceCurve, h2, h4, h6]
  have hd : (sourceCurve V.a₁ V.a₃).Δ = W.Δ := by
    rw [← hv]
    exact integralTangentChange_discriminant W xR sR yR
  have hc' : (sourceCurve V.a₁ V.a₃).c₄ = W.c₄ := by
    rw [← hv]
    exact integralTangentChange_cFour W xR sR yR
  have hm : IsMinimal R ((sourceCurve V.a₁ V.a₃).baseChange K) := by
    rw [← hv]
    exact integralTangentChange_minimal W xR sR yR
  have hb : V.a₃ ∈ IsLocalRing.maximalIdeal R :=
    tangent_aThree_mem_maximalIdeal W xR sR yR he hsing
  have hcu : IsUnit (sourceCurve V.a₁ V.a₃).c₄ := by
    rw [hc']
    exact hc
  have hu := nodal_coefficient_units V.a₁ V.a₃ hb hcu
  refine ⟨sR, V.a₁, V.a₃, hv, hd, hc', hm, hb, hu.1, hu.2.1, hu.2.2, ?_⟩
  rw [← hd]
  exact nodal_native_valuation_relation V.a₁ V.a₃ hb hcu

end VasiuICM.NativeThreeTorsionTangentNormalization
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.exists_nodal_normalization_of_singular_threeTorsion
