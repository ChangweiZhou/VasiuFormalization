import RequestProject.Vasiu.NativeMinimalIntegralShortBasis
import RequestProject.Vasiu.NativeMinimalFullThreeBasisResidueCriterion
import RequestProject.Vasiu.ProjectiveVariableChangeOfCurveEq

/-! An original elliptic equation with its literal full three-basis produces
an integral minimal short equation and the precise discriminant/c4 unit
alternative. The nodal branch is retained: this is not good reduction. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra WeierstrassCurve
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

private theorem exists_basis_of_variableChange_eq
    (C : VariableChange K) (W' : WeierstrassCurve K) [W'.IsElliptic]
    (heq : C • W = W')
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3 (𝟙 _) P Q) :
    ∃ P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W').hom,
      (projectiveCommGroupScheme W').IsDrinfeldBasisOver 3 (𝟙 _) P' Q' ∧
      P'.val ≫ (projectiveVariableChangeIsoOfCurveEq W C W' heq).hom = P.val ∧
      Q'.val ≫ (projectiveVariableChangeIsoOfCurveEq W C W' heq).hom = Q.val := by
  subst W'
  simpa only [projectiveVariableChangeIsoOfCurveEq, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp]
    using! exists_variableChange_basis_with_readback W C P Q hb

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Invertible (2 : R)] [Invertible (3 : R)]
  [Algebra R K] [IsFractionRing R K]

/-- No minimality, short equation, or basis on a replacement model is supplied.
The coefficient change and all original marked-section readbacks are produced. -/
theorem exists_original_fullThreeBasis_integralMinimalShort_residue_model
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3 (𝟙 _) P Q) :
    ∃ V : WeierstrassCurve R, ∃ hE : (V.baseChange K).IsElliptic,
      letI := hE
      ∃ C : VariableChange K, ∃ heq : C • W = V.baseChange K,
        V.IsShortNF ∧ IsMinimal R (V.baseChange K) ∧
        (IsUnit V.Δ ∨ IsUnit V.c₄) ∧
        ∃ P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
            (projectiveCommGroupScheme (V.baseChange K)).hom,
          (projectiveCommGroupScheme (V.baseChange K)).IsDrinfeldBasisOver 3 (𝟙 _) P' Q' ∧
          P'.val ≫ (projectiveVariableChangeIsoOfCurveEq W C (V.baseChange K) heq).hom = P.val ∧
          Q'.val ≫ (projectiveVariableChangeIsoOfCurveEq W C (V.baseChange K) heq).hom = Q.val := by
  obtain ⟨C₁, hmin, P₁, Q₁, hb₁, _, _⟩ :=
    exists_minimal_variableChange_full_basis W R P Q hb
  letI := hmin
  obtain ⟨V, hshort, C₂, hV, hmin₂, _, _, _, _, _⟩ :=
    exists_integralShort_minimal_full_basis R (C₁ • W) P₁ Q₁ hb₁
  have heq : (C₂ * C₁) • W = V.baseChange K := by
    rw [mul_smul]
    exact hV.symm
  have hE : (V.baseChange K).IsElliptic := by
    rw [← heq]
    infer_instance
  letI := hE
  letI := hshort
  have hminV : IsMinimal R (V.baseChange K) := by
    rw [hV]
    exact hmin₂
  letI := hminV
  obtain ⟨P', Q', hb', hP', hQ'⟩ :=
    exists_basis_of_variableChange_eq W (C₂ * C₁) (V.baseChange K) heq P Q hb
  have hu : IsUnit V.Δ ∨ IsUnit V.c₄ :=
    nativeMinimal_fullThreeBasis_discriminant_or_cFour_unit V
      (isUnit_of_invertible (2 : R)) (isUnit_of_invertible (3 : R)) P' Q' hb'
  exact ⟨V, hE, C₂ * C₁, heq, hshort, hminV, hu, P', Q', hb', hP', hQ'⟩

#print axioms exists_original_fullThreeBasis_integralMinimalShort_residue_model
end VasiuICM.WeierstrassCubic
