import RequestProject.Vasiu.WeierstrassCubicNegationOverlap

/-! # Negation on the original projective Weierstrass cubic

The invariant Z chart and D(-1-a₁u-a₃v) inside the actual Y chart cover the
entire original cubic. Their literal quotient-ring involutions glue over
the constructed intersection. No ellipticity, reducedness, or field
hypothesis is used anywhere in this construction.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem negationY_basicOpens_sup :
    PrimeSpectrum.basicOpen (affineV W) ⊔ PrimeSpectrum.basicOpen (negationYDenominator W) = ⊤ := by
  have h : (⨆ i : Fin 2, PrimeSpectrum.basicOpen
      ((![affineV W, negationYDenominator W] : Fin 2 → YAffineRing W) i)) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
    simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
      using negationY_cover_span W
  apply top_unique
  rw [← h]
  refine iSup_le fun i => ?_
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

instance negationYMap_isOpenImmersion :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (negationYMap W))) := by
  dsimp only [negationYMap]
  infer_instance

theorem negationYMap_opensRange :
    (Spec.map (CommRingCat.ofHom (negationYMap W))).opensRange =
      PrimeSpectrum.basicOpen (negationYDenominator W) := by
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (NegationYRing W) (negationYDenominator W)

/-- The two invariant affine domains cover the original cubic. -/
theorem negationDomains_sup_eq_top :
    (affineChartInclusion W).opensRange ⊔ (negationYInclusion W).opensRange = ⊤ := by
  have hy : (inputYChartInclusion W).opensRange ≤
      (affineChartInclusion W).opensRange ⊔ (negationYInclusion W).opensRange := by
    intro p hp
    obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hp
    have hq : q ∈ PrimeSpectrum.basicOpen (affineV W) ⊔
        PrimeSpectrum.basicOpen (negationYDenominator W) := by
      rw [negationY_basicOpens_sup]
      trivial
    rcases hq with hv | hn
    · apply Or.inl
      have h : q ∈ inputYChartInclusion W ⁻¹ᵁ (affineChartInclusion W).opensRange := by
        rw [affineChartInclusion_opensRange, inputYChartInclusion_preimage_z]
        exact hv
      exact h
    · apply Or.inr
      rw [← negationYMap_opensRange] at hn
      obtain ⟨r, hr⟩ := Scheme.Hom.mem_opensRange.mp hn
      apply Scheme.Hom.mem_opensRange.mpr
      refine ⟨r, ?_⟩
      change inputYChartInclusion W ((Spec.map (CommRingCat.ofHom (negationYMap W))) r) = _
      rw [hr]
  apply top_unique
  rw [← inputChartInclusions_sup_eq_top W]
  exact sup_le hy le_sup_left

private def negationChart : Bool → Scheme.{u}
  | false => Spec (CommRingCat.of (AffineCoordinateRing W))
  | true => negationYScheme W
private def negationChartInclusion : ∀ b, negationChart W b ⟶ projectiveScheme W
  | false => affineChartInclusion W
  | true => negationYInclusion W

def negationOpenCover : (projectiveScheme W).OpenCover where
  I₀ := Bool
  X := negationChart W
  f := negationChartInclusion W
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro p
      have hp : p ∈ (affineChartInclusion W).opensRange ⊔ (negationYInclusion W).opensRange := by
        rw [negationDomains_sup_eq_top]
        trivial
      rcases hp with ha | hn
      · obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp ha
        exact ⟨false, q, hq⟩
      · obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hn
        exact ⟨true, q, hq⟩
    · intro b
      cases b <;> dsimp only [negationChartInclusion] <;> infer_instance

private def negationChartMap : ∀ b, (negationOpenCover W).X b ⟶ projectiveScheme W
  | false => affineNegation W ≫ affineChartInclusion W
  | true => negationY W ≫ negationYInclusion W

private theorem negationChartMap_compatible : ∀ i j,
    pullback.fst ((negationOpenCover W).f i) ((negationOpenCover W).f j) ≫ negationChartMap W i =
      pullback.snd _ _ ≫ negationChartMap W j := by
  intro i j
  cases i <;> cases j
  · change pullback.fst (affineChartInclusion W) (affineChartInclusion W) ≫ _ =
      pullback.snd _ _ ≫ _
    rw [fst_eq_snd_of_mono_eq]
  · exact (TwoOpenUnion.agreement (negationYInclusion W) (affineChartInclusion W)
      (negationOverlap_isPullback W) (negationY W ≫ negationYInclusion W)
      (affineNegation W ≫ affineChartInclusion W) (negationOverlap_agreement W)
      _ _ (pullback.condition.symm)).symm
  · exact TwoOpenUnion.agreement (negationYInclusion W) (affineChartInclusion W)
      (negationOverlap_isPullback W) (negationY W ≫ negationYInclusion W)
      (affineNegation W ≫ affineChartInclusion W) (negationOverlap_agreement W)
      _ _ (pullback.condition)
  · change pullback.fst (negationYInclusion W) (negationYInclusion W) ≫ _ =
      pullback.snd _ _ ≫ _
    rw [fst_eq_snd_of_mono_eq]

/-- The actual projective morphism [X:Y:Z] ↦ [X:-Y-a₁X-a₃Z:Z]. -/
def projectiveNegation : projectiveScheme W ⟶ projectiveScheme W :=
  (negationOpenCover W).glueMorphisms (negationChartMap W) (negationChartMap_compatible W)

@[reassoc (attr := simp)] theorem projectiveNegation_affine :
    affineChartInclusion W ≫ projectiveNegation W = affineNegation W ≫ affineChartInclusion W :=
  (negationOpenCover W).ι_glueMorphisms _ _ false

@[reassoc (attr := simp)] theorem projectiveNegation_y :
    negationYInclusion W ≫ projectiveNegation W = negationY W ≫ negationYInclusion W :=
  (negationOpenCover W).ι_glueMorphisms _ _ true

@[reassoc] theorem projectiveNegation_over :
    projectiveNegation W ≫ structureMorphism W = structureMorphism W := by
  apply (negationOpenCover W).hom_ext
  intro b
  cases b
  · change affineChartInclusion W ≫ (projectiveNegation W ≫ structureMorphism W) = _
    rw [← Category.assoc, projectiveNegation_affine, Category.assoc, affineNegation_over]
    rfl
  · change negationYInclusion W ≫ (projectiveNegation W ≫ structureMorphism W) = _
    rw [← Category.assoc, projectiveNegation_y, Category.assoc, negationY_over]
    rfl

/-- Negation is an involution of the original scheme, including over nonreduced bases. -/
@[reassoc] theorem projectiveNegation_involutive :
    projectiveNegation W ≫ projectiveNegation W = 𝟙 (projectiveScheme W) := by
  apply (negationOpenCover W).hom_ext
  intro b
  cases b
  · change affineChartInclusion W ≫ (projectiveNegation W ≫ projectiveNegation W) = _
    simp only [← Category.assoc, projectiveNegation_affine]
    rw [Category.assoc, projectiveNegation_affine, ← Category.assoc,
      affineNegation_involutive, Category.id_comp, Category.comp_id]
    rfl
  · change negationYInclusion W ≫ (projectiveNegation W ≫ projectiveNegation W) = _
    simp only [← Category.assoc, projectiveNegation_y]
    rw [Category.assoc, projectiveNegation_y, ← Category.assoc,
      negationY_involutive, Category.id_comp, Category.comp_id]
    rfl

/-- The induced automorphism of the original projective cubic. -/
def projectiveNegationIso : projectiveScheme W ≅ projectiveScheme W where
  hom := projectiveNegation W
  inv := projectiveNegation W
  hom_inv_id := projectiveNegation_involutive W
  inv_hom_id := projectiveNegation_involutive W

theorem projectiveNegation_unique (f : projectiveScheme W ⟶ projectiveScheme W)
    (ha : affineChartInclusion W ≫ f = affineNegation W ≫ affineChartInclusion W)
    (hn : negationYInclusion W ≫ f = negationY W ≫ negationYInclusion W) :
    f = projectiveNegation W := by
  apply (negationOpenCover W).hom_ext
  intro b
  cases b
  · exact ha.trans (projectiveNegation_affine W).symm
  · exact hn.trans (projectiveNegation_y W).symm

end VasiuICM.WeierstrassCubic
