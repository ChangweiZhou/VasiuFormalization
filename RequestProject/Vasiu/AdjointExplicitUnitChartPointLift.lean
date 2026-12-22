import RequestProject.Vasiu.GL2AdjointFppfChartV

/-! Actual unit-chart lifts over arbitrary commutative rational algebras.
No inference from fppf surjectivity on points, Hilbert 90, or Picard triviality
is used. This does not assert finite-adelic point surjectivity. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.GL2Adjoint
open AffineGroupHopf

section ChartEvaluation
variable {A F : Type} [CommRing A] [Algebra ℚ A] [CommRing F] [Algebra ℚ F]

def unitLocalizationEvaluation (z : A) (φ : A →ₐ[ℚ] F) (hz : IsUnit (φ z)) :
    Localization.Away z →ₐ[ℚ] F :=
  IsLocalization.liftAlgHom (M := Submonoid.powers z) (f := φ) (by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact hz.pow n)

@[simp] theorem unitLocalizationEvaluation_algebraMap
    (z : A) (φ : A →ₐ[ℚ] F) (hz : IsUnit (φ z)) (a : A) :
    unitLocalizationEvaluation z φ hz (algebraMap A (Localization.Away z) a) = φ a :=
  IsLocalization.lift_eq _ a

/-- Evaluate the chart's Laurent coordinate at the genuine unit one. -/
def unitLaurentChartEvaluation (z : A) (φ : A →ₐ[ℚ] F) (hz : IsUnit (φ z)) :
    LaurentPolynomial (Localization.Away z) →ₐ[ℚ] F where
  toRingHom := LaurentPolynomial.eval₂ (unitLocalizationEvaluation z φ hz).toRingHom (1 : Fˣ)
  commutes' r := by
    change LaurentPolynomial.eval₂ (unitLocalizationEvaluation z φ hz).toRingHom
      (1 : Fˣ) (algebraMap ℚ (LaurentPolynomial (Localization.Away z)) r) = _
    rw [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    exact (unitLocalizationEvaluation z φ hz).commutes r

@[simp] theorem unitLaurentChartEvaluation_C
    (z : A) (φ : A →ₐ[ℚ] F) (hz : IsUnit (φ z)) (a : A) :
    unitLaurentChartEvaluation z φ hz
      (LaurentPolynomial.C (algebraMap A (Localization.Away z) a)) = φ a := by
  change LaurentPolynomial.eval₂ _ (1 : Fˣ) _ = _
  rw [LaurentPolynomial.eval₂_C]
  exact unitLocalizationEvaluation_algebraMap z φ hz a
end ChartEvaluation

variable {F : Type} [CommRing F] [Algebra ℚ F]

def unitPointLiftU (φ : pgl2.Coord →ₐ[ℚ] F) (h : IsUnit (φ chartU)) :
    gl2.Coord →ₐ[ℚ] F :=
  (unitLaurentChartEvaluation chartU φ h).comp reconstructedUPoint

def unitPointLiftV (φ : pgl2.Coord →ₐ[ℚ] F) (h : IsUnit (φ chartV)) :
    gl2.Coord →ₐ[ℚ] F :=
  (unitLaurentChartEvaluation chartV φ h).comp reconstructedVPoint

theorem unitPointLiftU_over (φ : pgl2.Coord →ₐ[ℚ] F) (h : IsUnit (φ chartU))
    (a : pgl2.Coord) :
    unitPointLiftU φ h (adjointQuotient a) = φ a := by
  have ha := AlgHom.congr_fun reconstructedAdjointAlgHom_eq_localizedCoefficient a
  change reconstructedUPoint (adjointQuotient a) =
    LaurentPolynomial.C (algebraMap pgl2.Coord (Localization.Away chartU) a) at ha
  change unitLaurentChartEvaluation chartU φ h (reconstructedUPoint (adjointQuotient a)) = φ a
  rw [ha, unitLaurentChartEvaluation_C]

theorem unitPointLiftV_over (φ : pgl2.Coord →ₐ[ℚ] F) (h : IsUnit (φ chartV))
    (a : pgl2.Coord) :
    unitPointLiftV φ h (adjointQuotient a) = φ a := by
  have ha := AlgHom.congr_fun reconstructedVAdjointAlgHom_eq_localizedCoefficient a
  change reconstructedVPoint (adjointQuotient a) =
    LaurentPolynomial.C (algebraMap pgl2.Coord (Localization.Away chartV) a) at ha
  change unitLaurentChartEvaluation chartV φ h (reconstructedVPoint (adjointQuotient a)) = φ a
  rw [ha, unitLaurentChartEvaluation_C]

#print axioms unitLaurentChartEvaluation_C
#print axioms unitPointLiftU_over
#print axioms unitPointLiftV_over
end VasiuICM.GL2Adjoint
