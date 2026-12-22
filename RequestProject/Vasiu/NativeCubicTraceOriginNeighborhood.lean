import RequestProject.Vasiu.NativeCubicTraceRegularOpen
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhood

/-! Actual original-origin neighbourhood where all nonzero-kernel translated
coordinates are regular. The only point condition is that the enumerated
nonzero kernel points are nonzero; the period application proves this from
its exact lattice kernel. The neighbourhood and its denominator are produced. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] [DecidableEq K]
  (W : WeierstrassCurve K) [W.IsElliptic]

theorem nonzero_affinePointToSection_range (P : W.toAffine.Point) (hP : P ≠ 0) :
    Set.range (affinePointToSection W P).val ⊆ Set.range (affineChartInclusion W) := by
  cases P with
  | zero => exact False.elim (hP rfl)
  | some _ _ h =>
    rintro _ ⟨a,rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom (affineEquationAlgHom W h.1).toRingHom) a,rfl⟩

def traceOriginRegularOpen {ι : Type v} [Finite ι] (P : ι → W.toAffine.Point) :
    TopologicalSpace.Opens (PrimeSpectrum (OriginParameterRing W)) :=
  ⟨⋂ i, ((originParameterInclusion W ≫ (affinePointTranslationIso W (P i)).hom) ⁻¹ᵁ
      (affineChartInclusion W).opensRange).1,
    isOpen_iInter_of_finite (fun i =>
      ((originParameterInclusion W ≫ (affinePointTranslationIso W (P i)).hom) ⁻¹ᵁ
        (affineChartInclusion W).opensRange).isOpen)⟩

theorem traceOriginRegularOpen_contains_origin {ι : Type v} [Finite ι]
    (P : ι → W.toAffine.Point) (hP : ∀ i, P i ≠ 0) :
    Set.range (PrimeSpectrum.comap (originParameterAugmentation W)) ⊆
      (traceOriginRegularOpen W P : Set (PrimeSpectrum (OriginParameterRing W))) := by
  rintro _ ⟨a,rfl⟩
  apply Set.mem_iInter.mpr
  intro i
  change (originParameterInclusion W ≫ (affinePointTranslationIso W (P i)).hom)
    (originParameterOrigin W a) ∈ (affineChartInclusion W).opensRange
  have hz : originParameterOrigin W ≫
      (originParameterInclusion W ≫ (affinePointTranslationIso W (P i)).hom) =
        (affinePointToSection W (P i)).val := by
    rw [← Category.assoc, originParameterOrigin_inclusion, ← yOriginSection_eq_zeroSection]
    simpa only [affinePointToSection_zero, zero_add] using!
      affinePointTranslationIso_on_point W (P i) 0
  have ha := congrArg (fun f : Spec (CommRingCat.of K) ⟶ projectiveScheme W => f a) hz
  change ((originParameterOrigin W ≫
    (originParameterInclusion W ≫ (affinePointTranslationIso W (P i)).hom)) a) ∈ _
  rw [hz]
  exact Scheme.Hom.mem_opensRange.mpr
    (nonzero_affinePointToSection_range W (P i) (hP i) ⟨a,rfl⟩)

/-- A single original principal localization contains the whole origin and
makes every nonzero translated x/y regular. No denominator premise remains. -/
theorem exists_traceOriginNeighborhood {ι : Type v} [Finite ι]
    (P : ι → W.toAffine.Point) (hP : ∀ i, P i ≠ 0) :
    ∃ s : OriginParameterRing W, originParameterAugmentation W s = 1 ∧
      ∀ i, Set.range (originNeighborhoodInclusion W s ≫
        (affinePointTranslationIso W (P i)).hom) ⊆ Set.range (affineChartInclusion W) := by
  obtain ⟨s,hs,hsU⟩ := exists_augmentation_eq_one_basicOpen_subset
    (originParameterAugmentation W) (originParameterAugmentation_surjective W)
    (traceOriginRegularOpen W P) (traceOriginRegularOpen_contains_origin W P hP)
  refine ⟨s,hs,?_⟩
  intro i y hy
  obtain ⟨x,rfl⟩ := hy
  have hx : PrimeSpectrum.comap
      (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)) x ∈
      PrimeSpectrum.basicOpen s := by
    change PrimeSpectrum.comap
      (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)) x ∈
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (OriginParameterRing W)))
    rw [← PrimeSpectrum.localization_away_comap_range (OriginNeighborhoodRing W s) s]
    exact ⟨x,rfl⟩
  exact Scheme.Hom.mem_opensRange.mp (Set.mem_iInter.mp (hsU hx) i)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.exists_traceOriginNeighborhood
