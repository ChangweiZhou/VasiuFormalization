import RequestProject.Vasiu.DeuringThreeYNegationCoverAlgebra
import RequestProject.Vasiu.NativeCubicAffineCoordinateOpens
import RequestProject.Vasiu.WeierstrassCubicProjectiveNegation

/-! The actual Y-open and its inverse image under native negation cover the
Deuring source when its actual coefficient b is a unit. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K)

theorem affine_y_negY_basicOpens_sup (hb : IsUnit b) :
    PrimeSpectrum.basicOpen (affineY (sourceCurve a b)) ⊔
      PrimeSpectrum.basicOpen (affineNegationRingHom (sourceCurve a b)
        (affineY (sourceCurve a b))) = ⊤ := by
  have h : (⨆ i : Fin 2, PrimeSpectrum.basicOpen
      ((![affineY (sourceCurve a b), affineNegationRingHom (sourceCurve a b)
        (affineY (sourceCurve a b))] : Fin 2 → AffineCoordinateRing (sourceCurve a b)) i)) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
    simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
      using affine_y_negY_span a b hb
  apply top_unique
  rw [← h]
  refine iSup_le fun i => ?_
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

theorem affine_preimage_negatedY :
    affineChartInclusion (sourceCurve a b) ⁻¹ᵁ
      (projectiveNegation (sourceCurve a b) ⁻¹ᵁ
        (inputYChartInclusion (sourceCurve a b)).opensRange) =
      PrimeSpectrum.basicOpen (affineNegationRingHom (sourceCurve a b)
        (affineY (sourceCurve a b))) := by
  rw [← Scheme.Hom.comp_preimage, projectiveNegation_affine,
    Scheme.Hom.comp_preimage, nativeAffineChart_preimage_y]
  unfold affineNegation
  rw [SpecMap_preimage_basicOpen]
  rfl

theorem inputY_negatedY_sup_eq_top (hb : IsUnit b) :
    (inputYChartInclusion (sourceCurve a b)).opensRange ⊔
      projectiveNegation (sourceCurve a b) ⁻¹ᵁ
        (inputYChartInclusion (sourceCurve a b)).opensRange = ⊤ := by
  have ha : (affineChartInclusion (sourceCurve a b)).opensRange ≤
      (inputYChartInclusion (sourceCurve a b)).opensRange ⊔
        projectiveNegation (sourceCurve a b) ⁻¹ᵁ
          (inputYChartInclusion (sourceCurve a b)).opensRange := by
    intro p hp
    obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hp
    have hq : q ∈ PrimeSpectrum.basicOpen (affineY (sourceCurve a b)) ⊔
        PrimeSpectrum.basicOpen (affineNegationRingHom (sourceCurve a b)
          (affineY (sourceCurve a b))) := by
      rw [affine_y_negY_basicOpens_sup a b hb]
      trivial
    rcases hq with hy | hn
    · left
      have h : q ∈ affineChartInclusion (sourceCurve a b) ⁻¹ᵁ
          (inputYChartInclusion (sourceCurve a b)).opensRange := by
        rw [nativeAffineChart_preimage_y]
        exact hy
      exact h
    · right
      have h : q ∈ affineChartInclusion (sourceCurve a b) ⁻¹ᵁ
          (projectiveNegation (sourceCurve a b) ⁻¹ᵁ
            (inputYChartInclusion (sourceCurve a b)).opensRange) := by
        rw [affine_preimage_negatedY]
        exact hn
      exact h
  apply top_unique
  rw [← inputChartInclusions_sup_eq_top (sourceCurve a b)]
  exact sup_le le_sup_left ha

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.affine_preimage_negatedY
#print axioms VasiuICM.DeuringThreeCandidate.inputY_negatedY_sup_eq_top
