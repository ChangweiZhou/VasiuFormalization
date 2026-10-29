import RequestProject.Vasiu.DeuringThreeOriginNeighborhoodCoverAlgebra
import RequestProject.Vasiu.DeuringThreeLocalizedOriginReadback
import RequestProject.Vasiu.NativeCubicAffineCoordinateOpens

/-! Actual open refinement of the native source Y-chart by the x-invertible
chart and the constructed H-neighborhood. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart
variable {K : Type u} [Field K] (a b : K)

instance originLocalizationMap_isOpenImmersion :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (originLocalizationMap a b))) := by
  unfold originLocalizationMap
  infer_instance

instance originNeighborhoodInclusion_isOpenImmersion :
    IsOpenImmersion (originNeighborhoodInclusion a b) := by
  unfold originNeighborhoodInclusion originLocalizationMap
  infer_instance

theorem originLocalizationMap_opensRange :
    (Spec.map (CommRingCat.ofHom (originLocalizationMap a b))).opensRange =
      PrimeSpectrum.basicOpen (originDenominator a b) := by
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (LocalizedOrigin a b) (originDenominator a b)

theorem originNeighborhoodInclusion_opensRange :
    (originNeighborhoodInclusion a b).opensRange =
      inputYChartInclusion (sourceCurve a b) ''ᵁ PrimeSpectrum.basicOpen (originDenominator a b) := by
  dsimp only [originNeighborhoodInclusion]
  rw [Scheme.Hom.opensRange_comp, originLocalizationMap_opensRange]

theorem originY_u_basicOpen_le_v :
    PrimeSpectrum.basicOpen (affineU (sourceCurve a b)) ≤
      PrimeSpectrum.basicOpen (affineV (sourceCurve a b)) := by
  rw [← PrimeSpectrum.basicOpen_pow (affineU (sourceCurve a b)) 3 (by decide),
    ← originY_source_equation, PrimeSpectrum.basicOpen_mul]
  exact inf_le_left

theorem originY_preimage_puncturedAffine :
    inputYChartInclusion (sourceCurve a b) ⁻¹ᵁ
        (nativePuncturedAffineChart (sourceCurve a b)).opensRange =
      PrimeSpectrum.basicOpen (affineU (sourceCurve a b)) := by
  rw [nativePuncturedAffineChart_opensRange, Scheme.Hom.preimage_inf,
    affineChartInclusion_opensRange, inputYChartInclusion_preimage_z,
    nativeInputYChart_preimage_x]
  exact inf_eq_right.mpr (originY_u_basicOpen_le_v a b)

theorem originY_basicOpens_sup :
    PrimeSpectrum.basicOpen (affineU (sourceCurve a b)) ⊔
      PrimeSpectrum.basicOpen (originDenominator a b) = ⊤ := by
  have h : (⨆ i : Fin 2, PrimeSpectrum.basicOpen
      ((![affineU (sourceCurve a b), originDenominator a b] : Fin 2 →
        YAffineRing (sourceCurve a b)) i)) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
    simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
      using originY_neighborhood_span a b
  apply top_unique
  rw [← h]
  refine iSup_le fun i => ?_
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

theorem inputYChart_le_punctured_sup_origin :
    (inputYChartInclusion (sourceCurve a b)).opensRange ≤
      (nativePuncturedAffineChart (sourceCurve a b)).opensRange ⊔
        (originNeighborhoodInclusion a b).opensRange := by
  intro p hp
  obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hp
  have hq : q ∈ PrimeSpectrum.basicOpen (affineU (sourceCurve a b)) ⊔
      PrimeSpectrum.basicOpen (originDenominator a b) := by
    rw [originY_basicOpens_sup]
    trivial
  rcases hq with hu | hh
  · left
    have h : q ∈ inputYChartInclusion (sourceCurve a b) ⁻¹ᵁ
        (nativePuncturedAffineChart (sourceCurve a b)).opensRange := by
      rw [originY_preimage_puncturedAffine]
      exact hu
    exact h
  · right
    rw [← originLocalizationMap_opensRange] at hh
    obtain ⟨r, hr⟩ := Scheme.Hom.mem_opensRange.mp hh
    apply Scheme.Hom.mem_opensRange.mpr
    refine ⟨r, ?_⟩
    change inputYChartInclusion (sourceCurve a b)
      (Spec.map (CommRingCat.ofHom (originLocalizationMap a b)) r) = _
    rw [hr]

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.originY_preimage_puncturedAffine
#print axioms VasiuICM.DeuringThreeCandidate.inputYChart_le_punctured_sup_origin
