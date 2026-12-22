import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasis
import RequestProject.Vasiu.IntrinsicThreeBasisAlignedNodalStep
import RequestProject.Vasiu.DeuringThreeSelectedHigherBasisNormalization
import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension
import RequestProject.Vasiu.DeuringThreeIntegralFieldNormalization

/-! An original higher intrinsic basis produces an actual nodal coefficient
step AND a full higher basis on its literal normalized source with lower first
generator (0,0). Neither the lower basis nor generator alignment is supplied. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
open WeierstrassCurve NativeThreeTorsionTangentNormalization DeuringThreeCandidate
open IsDedekindDomain.HeightOneSpectrum
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem intrinsicHigherBasis_exists_aligned_minimal_nodal_step
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (hΔ : ¬ IsUnit W.Δ)
    (n : ℕ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (h : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver (3*3^n)
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ∃ (x y s a b : R)
      (hnorm : integralTangentChange x s y • W = sourceCurve a b),
      ∃ hsource : (sourceCurve (algebraMap R K a) (algebraMap R K b)).IsElliptic,
      letI := hsource
      ∃ A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
          (projectiveCommGroupScheme (sourceCurve (algebraMap R K a) (algebraMap R K b))).hom,
        (projectiveCommGroupScheme (sourceCurve (algebraMap R K a) (algebraMap R K b))).IsDrinfeldBasisOver
          (3*3^n) (𝟙 _) A B ∧
        ((projectiveCommGroupScheme (sourceCurve (algebraMap R K a) (algebraMap R K b))).toAnthropicRelativeGroupLaw.nsmul
          (𝟙 _) (3^n) A).val = positiveKernelSection (algebraMap R K a) (algebraMap R K b) ∧
        (sourceCurve a b).Δ = W.Δ ∧
        IsMinimal R ((sourceCurve a b).baseChange K) ∧
        IsMinimal R ((targetCurve a b).baseChange K) ∧
        ((targetCurve a b).baseChange K).IsElliptic ∧
        ¬ IsUnit (targetCurve a b).Δ ∧ IsUnit (targetCurve a b).c₄ ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W.Δ) =
          (valuation K (IsDiscreteValuationRing.maximalIdeal R)
            (algebraMap R K (targetCurve a b).Δ)) ^ 3 := by
  letI : IsProper (structureMorphism (W.baseChange K)) := structureMorphism_isProper _
  letI : IsSeparated (projectiveCommGroupScheme (W.baseChange K)).hom := by
    change IsSeparated (structureMorphism (W.baseChange K))
    infer_instance
  letI : SmoothOfRelativeDimension 1 (projectiveCommGroupScheme (W.baseChange K)).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension (W.baseChange K)
  have hmap : algebraMap R K (3 : R) = (3 : K) := map_natCast (algebraMap R K) 3
  have h3K : IsUnit (3 : K) := by simpa only [hmap] using! h3.map (algebraMap R K)
  letI : Etale ((projectiveCommGroupScheme (W.baseChange K)).torsion 3).hom :=
    projectiveCommGroupScheme_torsion_etale (W.baseChange K) 3 h3K
  letI : Etale ((projectiveCommGroupScheme (W.baseChange K)).torsion (3*3^n)).hom :=
    projectiveCommGroupScheme_torsion_etale (W.baseChange K) (3*3^n) (by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using! h3K.mul (h3K.pow n))
  have hn : 2 ≤ 3*3^n := by have hp : 0 < 3^n := Nat.pow_pos (by omega : 0 < 3); omega
  have hdiv : (3*3^n)/3 = 3^n := by omega
  have hl := h.lower (projectiveCommGroupScheme (W.baseChange K)) (m := 3) hn
    (show 3 ∣ 3*3^n from dvd_mul_right 3 (3^n))
  simp only [hdiv] at hl
  obtain ⟨i,x,y,s,a,b,hnorm,hselected,hd,hm,hmt,hell,hnon,hc,hv⟩ :=
    intrinsicThreeBasis_exists_aligned_minimal_nodal_step W h2 h3 hΔ
      ((projectiveCommGroupScheme (W.baseChange K)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3^n) P)
      ((projectiveCommGroupScheme (W.baseChange K)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3^n) Q) hl
  have hfield : (integralTangentChange x s y).map (algebraMap R K) • W.baseChange K =
      sourceCurve (algebraMap R K a) (algebraMap R K b) :=
    integralTangent_field_curve_eq W x s y a b hnorm
  letI : (sourceCurve (algebraMap R K a) (algebraMap R K b)).IsElliptic := by
    rw [← hfield]
    infer_instance
  have hselected' : positiveKernelSection (algebraMap R K a) (algebraMap R K b) ≫
      (projectiveVariableChangeIsoOfCurveEq (W.baseChange K)
        ((integralTangentChange x s y).map (algebraMap R K))
        (sourceCurve (algebraMap R K a) (algebraMap R K b)) hfield).hom =
      ((projectiveCommGroupScheme (W.baseChange K)).threeFourSection
        ((projectiveCommGroupScheme (W.baseChange K)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3^n) P)
        ((projectiveCommGroupScheme (W.baseChange K)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3^n) Q) i).val := by
    exact (integralTangent_field_positiveSection W x s y a b hnorm).trans hselected
  obtain ⟨A,B,hAB,hA⟩ := exists_selected_normalized_higher_basis (W.baseChange K)
    (algebraMap R K a) (algebraMap R K b)
    ((integralTangentChange x s y).map (algebraMap R K)) hfield (3^n) P Q h i hselected'
  exact ⟨x,y,s,a,b,hnorm,inferInstance,A,B,hAB,hA,hd,hm,hmt,hell,hnon,hc,hv⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicHigherBasis_exists_aligned_minimal_nodal_step
