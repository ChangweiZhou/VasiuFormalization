import RequestProject.Vasiu.NativeMinimalIntegralShortNormalForm
import RequestProject.Vasiu.ProjectiveVariableChangeOfCurveEqHigherBasis

/-! Actual integral short normalization at ANY intrinsic level, retaining
minimality, the exact discriminant, and literal section readbacks through the
native projective variable-change iso. No good-reduction premise is used. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian WeierstrassCurve
namespace VasiuICM.WeierstrassCubic
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_integralShort_minimal_higher_basis
    (W : WeierstrassCurve R) [(W.baseChange K).IsElliptic] [IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (m : ℕ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (hb : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver m (𝟙 _) P Q) :
    ∃ C : VariableChange R,
      C.u = 1 ∧ (C • W).IsShortNF ∧ (C • W).Δ = W.Δ ∧
      IsMinimal R ((C • W).baseChange K) ∧
      ∃ hell : ((C • W).baseChange K).IsElliptic,
      letI := hell
      ∃ P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
          (projectiveCommGroupScheme ((C • W).baseChange K)).hom,
        (projectiveCommGroupScheme ((C • W).baseChange K)).IsDrinfeldBasisOver m (𝟙 _) P' Q' ∧
        P'.val ≫ (projectiveVariableChangeIsoOfCurveEq (W.baseChange K)
          (C.map (algebraMap R K)) ((C • W).baseChange K)
          (map_variableChange W C (algebraMap R K))).hom = P.val ∧
        Q'.val ≫ (projectiveVariableChangeIsoOfCurveEq (W.baseChange K)
          (C.map (algebraMap R K)) ((C • W).baseChange K)
          (map_variableChange W C (algebraMap R K))).hom = Q.val := by
  letI : Invertible (2 : R) := h2.invertible
  letI : Invertible (3 : R) := h3.invertible
  let C := W.toShortNF
  have he : C.map (algebraMap R K) • W.baseChange K = (C • W).baseChange K :=
    map_variableChange W C (algebraMap R K)
  letI : ((C • W).baseChange K).IsElliptic := by
    rw [← he]
    infer_instance
  let E := curveEqSectionEquiv (W.baseChange K) (C.map (algebraMap R K))
    ((C • W).baseChange K) he (𝟙 (Spec (CommRingCat.of K)))
  refine ⟨C, integralShortNormalForm_u W, inferInstance,
    integralShortNormalForm_discriminant W, nativeMinimal_integralShortNormalForm R W,
    inferInstance, E.symm P, E.symm Q, ?_, ?_, ?_⟩
  · exact curveEqSectionEquiv_symm_basis (W.baseChange K) (C.map (algebraMap R K))
      ((C • W).baseChange K) he (𝟙 _) m P Q hb
  · have hp := curveEqSectionEquiv_apply_val (W.baseChange K) (C.map (algebraMap R K))
      ((C • W).baseChange K) he (𝟙 _) (E.symm P)
    change (E (E.symm P)).val = _ at hp
    rw [E.apply_symm_apply] at hp
    exact hp.symm
  · have hq := curveEqSectionEquiv_apply_val (W.baseChange K) (C.map (algebraMap R K))
      ((C • W).baseChange K) he (𝟙 _) (E.symm Q)
    change (E (E.symm Q)).val = _ at hq
    rw [E.apply_symm_apply] at hq
    exact hq.symm

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.exists_integralShort_minimal_higher_basis
