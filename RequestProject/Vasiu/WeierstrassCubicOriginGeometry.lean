import RequestProject.Vasiu.WeierstrassCubicGlobalAdditionCommutativity

/-! # Actual origin-input geometry for the global unit laws -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual origin never lies in the affine Z chart, including over a
nonreduced coefficient ring. This is equality of scheme opens. -/
theorem yOriginSection_preimage_affine_eq_bot :
    yOriginSection W ⁻¹ᵁ (affineChartInclusion W).opensRange = ⊥ := by
  rw [yOriginSection, Scheme.Hom.comp_preimage, affineChartInclusion_opensRange,
    inputYChartInclusion_preimage_z, SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (yOriginRingHom W (WeierstrassCubicYChart.affineV W)) = ⊥
  rw [yOriginRingHom_V, PrimeSpectrum.basicOpen_zero]

/-- A common source of the origin and affine chart is the empty scheme. -/
theorem isEmpty_of_origin_eq_affine {T : Scheme.{u}}
    (f : T ⟶ Spec (CommRingCat.of A))
    (g : T ⟶ Spec (CommRingCat.of (AffineCoordinateRing W)))
    (h : f ≫ yOriginSection W = g ≫ affineChartInclusion W) : IsEmpty T := by
  refine ⟨fun p => ?_⟩
  have he : yOriginSection W (f p) = affineChartInclusion W (g p) := by
    simpa only [Scheme.Hom.comp_apply] using! congrArg (fun k : T ⟶ projectiveScheme W => k p) h
  have hp : f p ∈ yOriginSection W ⁻¹ᵁ (affineChartInclusion W).opensRange := by
    change yOriginSection W (f p) ∈ (affineChartInclusion W).opensRange
    rw [he]
    exact Scheme.Hom.mem_opensRange.mpr ⟨g p, rfl⟩
  rw [yOriginSection_preimage_affine_eq_bot] at hp
  exact hp

theorem origin_affine_hom_ext {T Z : Scheme.{u}}
    (f : T ⟶ Spec (CommRingCat.of A))
    (g : T ⟶ Spec (CommRingCat.of (AffineCoordinateRing W)))
    (h : f ≫ yOriginSection W = g ≫ affineChartInclusion W) (a b : T ⟶ Z) : a = b := by
  letI := isEmpty_of_origin_eq_affine W f g h
  exact (isInitialOfIsEmpty (X := T)).hom_ext a b

/-- The actual ordered pair (O,P) over the original base. -/
def leftOriginPair : projectiveScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  pullback.lift (structureMorphism W ≫ yOriginSection W) (𝟙 _) (by
    rw [Category.assoc, yOriginSection_over, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)] theorem leftOriginPair_fst :
    leftOriginPair W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      structureMorphism W ≫ yOriginSection W := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem leftOriginPair_snd :
    leftOriginPair W ≫ pullback.snd (structureMorphism W) (structureMorphism W) = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The actual ordered pair (P,O), obtained by the genuine input swap. -/
def rightOriginPair : projectiveScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  leftOriginPair W ≫ projectivePairSwap W

@[reassoc (attr := simp)] theorem rightOriginPair_fst :
    rightOriginPair W ≫ pullback.fst (structureMorphism W) (structureMorphism W) = 𝟙 _ := by
  simp only [rightOriginPair, Category.assoc, projectivePairSwap,
    pullbackSymmetry_hom_comp_fst, leftOriginPair_snd]

@[reassoc (attr := simp)] theorem rightOriginPair_snd :
    rightOriginPair W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      structureMorphism W ≫ yOriginSection W := by
  simp only [rightOriginPair, Category.assoc, projectivePairSwap,
    pullbackSymmetry_hom_comp_snd, leftOriginPair_fst]

end VasiuICM.WeierstrassCubic
