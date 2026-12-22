import RequestProject.Vasiu.GL2AdjointFppfChartV

/-! Actual field-valued lifts from the two explicit Laurent chart sections.
No inference from fppf surjectivity on points, Hilbert 90, or Picard triviality
is used. This does not assert finite-adelic point surjectivity. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.GL2Adjoint
open AffineGroupHopf

section ChartEvaluation
variable {A F : Type} [CommRing A] [Algebra ℚ A] [Field F] [Algebra ℚ F]

def fieldLocalizationEvaluation (z : A) (φ : A →ₐ[ℚ] F) (hz : φ z ≠ 0) :
    Localization.Away z →ₐ[ℚ] F :=
  IsLocalization.liftAlgHom (M := Submonoid.powers z) (f := φ) (by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hz).pow n)

@[simp] theorem fieldLocalizationEvaluation_algebraMap
    (z : A) (φ : A →ₐ[ℚ] F) (hz : φ z ≠ 0) (a : A) :
    fieldLocalizationEvaluation z φ hz (algebraMap A (Localization.Away z) a) = φ a :=
  IsLocalization.lift_eq _ a

/-- Evaluate the chart's Laurent coordinate at the genuine unit one. -/
def fieldLaurentChartEvaluation (z : A) (φ : A →ₐ[ℚ] F) (hz : φ z ≠ 0) :
    LaurentPolynomial (Localization.Away z) →ₐ[ℚ] F where
  toRingHom := LaurentPolynomial.eval₂ (fieldLocalizationEvaluation z φ hz).toRingHom (1 : Fˣ)
  commutes' r := by
    change LaurentPolynomial.eval₂ (fieldLocalizationEvaluation z φ hz).toRingHom
      (1 : Fˣ) (algebraMap ℚ (LaurentPolynomial (Localization.Away z)) r) = _
    rw [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    exact (fieldLocalizationEvaluation z φ hz).commutes r

@[simp] theorem fieldLaurentChartEvaluation_C
    (z : A) (φ : A →ₐ[ℚ] F) (hz : φ z ≠ 0) (a : A) :
    fieldLaurentChartEvaluation z φ hz
      (LaurentPolynomial.C (algebraMap A (Localization.Away z) a)) = φ a := by
  change LaurentPolynomial.eval₂ _ (1 : Fˣ) _ = _
  rw [LaurentPolynomial.eval₂_C]
  exact fieldLocalizationEvaluation_algebraMap z φ hz a
end ChartEvaluation

variable {F : Type} [Field F] [Algebra ℚ F]

def fieldPointLiftU (φ : pgl2.Coord →ₐ[ℚ] F) (h : φ chartU ≠ 0) :
    gl2.Coord →ₐ[ℚ] F :=
  (fieldLaurentChartEvaluation chartU φ h).comp reconstructedUPoint

def fieldPointLiftV (φ : pgl2.Coord →ₐ[ℚ] F) (h : φ chartV ≠ 0) :
    gl2.Coord →ₐ[ℚ] F :=
  (fieldLaurentChartEvaluation chartV φ h).comp reconstructedVPoint

theorem fieldPointLiftU_over (φ : pgl2.Coord →ₐ[ℚ] F) (h : φ chartU ≠ 0)
    (a : pgl2.Coord) :
    fieldPointLiftU φ h (adjointQuotient a) = φ a := by
  have ha := AlgHom.congr_fun reconstructedAdjointAlgHom_eq_localizedCoefficient a
  change reconstructedUPoint (adjointQuotient a) =
    LaurentPolynomial.C (algebraMap pgl2.Coord (Localization.Away chartU) a) at ha
  change fieldLaurentChartEvaluation chartU φ h (reconstructedUPoint (adjointQuotient a)) = φ a
  rw [ha, fieldLaurentChartEvaluation_C]

theorem fieldPointLiftV_over (φ : pgl2.Coord →ₐ[ℚ] F) (h : φ chartV ≠ 0)
    (a : pgl2.Coord) :
    fieldPointLiftV φ h (adjointQuotient a) = φ a := by
  have ha := AlgHom.congr_fun reconstructedVAdjointAlgHom_eq_localizedCoefficient a
  change reconstructedVPoint (adjointQuotient a) =
    LaurentPolynomial.C (algebraMap pgl2.Coord (Localization.Away chartV) a) at ha
  change fieldLaurentChartEvaluation chartV φ h (reconstructedVPoint (adjointQuotient a)) = φ a
  rw [ha, fieldLaurentChartEvaluation_C]

/-- The displayed two-chart cover gives an actual lift over every field. -/
theorem exists_fieldPointLift (φ : pgl2.Coord →ₐ[ℚ] F) :
    ∃ ψ : gl2.Coord →ₐ[ℚ] F, ∀ a : pgl2.Coord, ψ (adjointQuotient a) = φ a := by
  by_cases hU : φ chartU = 0
  · have hV : φ chartV ≠ 0 := by
      intro hv
      have h := congrArg φ chartU_sub_chartV
      rw [map_sub, map_one, hU, hv, sub_self] at h
      exact zero_ne_one h
    exact ⟨fieldPointLiftV φ hV, fieldPointLiftV_over φ hV⟩
  · exact ⟨fieldPointLiftU φ hU, fieldPointLiftU_over φ hU⟩

/-- Surjectivity of the actual represented point map, not just a covering
morphism in the fppf topology. In particular this applies over the rationals. -/
theorem adjointQuotient_fieldPoints_surjective :
    Function.Surjective (Hom.pointsMap (A := F) adjointQuotient) := by
  intro x
  obtain ⟨ψ, hψ⟩ := exists_fieldPointLift (Points.toAlgHom x)
  refine ⟨Points.ofAlgHom ψ, ?_⟩
  apply Points.ext
  intro a
  exact hψ a

#print axioms fieldLaurentChartEvaluation_C
#print axioms fieldPointLiftU_over
#print axioms fieldPointLiftV_over
#print axioms exists_fieldPointLift
#print axioms adjointQuotient_fieldPoints_surjective
end VasiuICM.GL2Adjoint
