import RequestProject.Vasiu.WeierstrassCubicOriginGeometry
import RequestProject.Vasiu.WeierstrassCubicOriginAffineComparison
import RequestProject.Vasiu.WeierstrassCubicOriginBothInfinityComparison

/-! # Left and right units for the actual global projective addition -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private theorem origin_source_isEmpty {T : Scheme.{u}}
    (l : T ⟶ pullback (structureMorphism W) (structureMorphism W))
    (b : T ⟶ Spec (CommRingCat.of A))
    (hw : l ≫ pullback.fst (structureMorphism W) (structureMorphism W) = b ≫ yOriginSection W)
    (ha : ∀ p : T, pullback.fst (structureMorphism W) (structureMorphism W) (l p) ∈
      (affineChartInclusion W).opensRange) : IsEmpty T := by
  refine ⟨fun p => ?_⟩
  have he := congrArg (fun f : T ⟶ projectiveScheme W => f p) hw
  simp only [Scheme.Hom.comp_apply] at he
  have hp : b p ∈ yOriginSection W ⁻¹ᵁ (affineChartInclusion W).opensRange := by
    change yOriginSection W (b p) ∈ (affineChartInclusion W).opensRange
    rw [← he]
    exact ha p
  rw [yOriginSection_preimage_affine_eq_bot] at hp
  exact hp

variable [W.IsElliptic]

theorem firstProjectiveAdditionSum_origin_left {T : Scheme.{u}}
    (l : T ⟶ firstProjectiveAdditionScheme W) (b : T ⟶ Spec (CommRingCat.of A))
    (hw : l ≫ firstProjectiveAdditionInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) = b ≫ yOriginSection W) :
    l ≫ firstProjectiveAdditionSum W = l ≫ firstProjectiveAdditionInclusion W ≫
      pullback.snd (structureMorphism W) (structureMorphism W) := by
  let C := TwoOpenUnion.cover (inputInfinityPairOpenInclusion W) (affinePairOpenInclusion W)
  apply Scheme.Cover.hom_ext (C.pullback₁ l)
  intro q
  change Bool at q
  cases q
  · let v := (C.pullback₁ l).f false
    let k := C.pullbackHom l false
    have hk : k ≫ inputInfinityToFirstProjective W = v ≫ l := C.pullbackHom_map l false
    have hi : k ≫ inputInfinityPairOpenInclusion W = v ≫ l ≫ firstProjectiveAdditionInclusion W := by
      simpa only [Category.assoc, inputInfinityToFirstProjective_inclusion] using!
        congrArg (fun f => f ≫ firstProjectiveAdditionInclusion W) hk
    have ho : k ≫ inputInfinityPairOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = (v ≫ b) ≫ yOriginSection W := by
      rw [← Category.assoc, hi]
      simpa only [Category.assoc] using! congrArg (fun f => v ≫ f) hw
    have hs := inputInfinityPairSum_scheme_origin_left W k (v ≫ b) ho
    change v ≫ (l ≫ firstProjectiveAdditionSum W) = _
    calc
      _ = k ≫ inputInfinityPairSum W := by
        rw [← Category.assoc, ← hk, Category.assoc, firstProjectiveAdditionSum_YZ]
      _ = k ≫ inputInfinityPairOpenInclusion W ≫
          pullback.snd (structureMorphism W) (structureMorphism W) := hs
      _ = _ := by rw [← Category.assoc, hi, Category.assoc, Category.assoc]
  · let v := (C.pullback₁ l).f true
    let k := C.pullbackHom l true
    have hk : k ≫ affinePairToFirstProjective W = v ≫ l := C.pullbackHom_map l true
    have hi : k ≫ affinePairOpenInclusion W = v ≫ l ≫ firstProjectiveAdditionInclusion W := by
      simpa only [Category.assoc, affinePairToFirstProjective_inclusion] using!
        congrArg (fun f => f ≫ firstProjectiveAdditionInclusion W) hk
    have ho : (v ≫ b) ≫ yOriginSection W =
        (k ≫ Spec.map (CommRingCat.ofHom (tangentPairLeft W))) ≫ affineChartInclusion W := by
      calc
        _ = v ≫ (l ≫ firstProjectiveAdditionInclusion W ≫
            pullback.fst (structureMorphism W) (structureMorphism W)) := by rw [hw, Category.assoc]
        _ = k ≫ affinePairOpenInclusion W ≫
            pullback.fst (structureMorphism W) (structureMorphism W) := by
          simpa only [Category.assoc] using!
            (congrArg (fun f => f ≫ pullback.fst (structureMorphism W) (structureMorphism W)) hi).symm
        _ = _ := by rw [affinePairOpenInclusion_fst, Category.assoc]
    exact origin_affine_hom_ext W (v ≫ b) _ ho _ _

theorem atLeastOneAffineAdditionSum_origin_left {T : Scheme.{u}}
    (l : T ⟶ atLeastOneAffineAdditionScheme W) (b : T ⟶ Spec (CommRingCat.of A))
    (hw : l ≫ atLeastOneAffineAdditionInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) = b ≫ yOriginSection W) :
    l ≫ atLeastOneAffineAdditionSum W = l ≫ atLeastOneAffineAdditionInclusion W ≫
      pullback.snd (structureMorphism W) (structureMorphism W) := by
  let C := TwoOpenUnion.cover (firstProjectiveAdditionInclusion W) (secondProjectiveAdditionInclusion W)
  apply Scheme.Cover.hom_ext (C.pullback₁ l)
  intro q
  change Bool at q
  cases q
  · let v := (C.pullback₁ l).f false
    let k := C.pullbackHom l false
    have hk : k ≫ firstProjectiveToAtLeastOneAffine W = v ≫ l := C.pullbackHom_map l false
    have hi : k ≫ firstProjectiveAdditionInclusion W = v ≫ l ≫ atLeastOneAffineAdditionInclusion W := by
      simpa only [Category.assoc, firstProjectiveToAtLeastOneAffine_inclusion] using!
        congrArg (fun f => f ≫ atLeastOneAffineAdditionInclusion W) hk
    have ho : k ≫ firstProjectiveAdditionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = (v ≫ b) ≫ yOriginSection W := by
      rw [← Category.assoc, hi]
      simpa only [Category.assoc] using! congrArg (fun f => v ≫ f) hw
    have hs := firstProjectiveAdditionSum_origin_left W k (v ≫ b) ho
    change v ≫ (l ≫ atLeastOneAffineAdditionSum W) = _
    calc
      _ = k ≫ firstProjectiveAdditionSum W := by
        rw [← Category.assoc, ← hk, Category.assoc, atLeastOneAffineAdditionSum_first]
      _ = k ≫ firstProjectiveAdditionInclusion W ≫
          pullback.snd (structureMorphism W) (structureMorphism W) := hs
      _ = _ := by rw [← Category.assoc, hi, Category.assoc, Category.assoc]
  · let v := (C.pullback₁ l).f true
    let k := C.pullbackHom l true
    have hk : k ≫ secondProjectiveToAtLeastOneAffine W = v ≫ l := C.pullbackHom_map l true
    have hi : k ≫ secondProjectiveAdditionInclusion W = v ≫ l ≫ atLeastOneAffineAdditionInclusion W := by
      simpa only [Category.assoc, secondProjectiveToAtLeastOneAffine_inclusion] using!
        congrArg (fun f => f ≫ atLeastOneAffineAdditionInclusion W) hk
    have ho : (k ≫ secondProjectiveAdditionInclusion W) ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = (v ≫ b) ≫ yOriginSection W := by
      rw [hi]
      simpa only [Category.assoc] using! congrArg (fun f => v ≫ f) hw
    have ha : ∀ p, pullback.fst (structureMorphism W) (structureMorphism W)
        ((k ≫ secondProjectiveAdditionInclusion W) p) ∈ (affineChartInclusion W).opensRange := by
      intro p
      have hp : secondProjectiveAdditionInclusion W (k p) ∈ secondProjectiveAdditionOpen W :=
        (k p).property
      exact (le_of_eq (secondProjectiveAdditionOpen_eq_firstAffine W)) hp
    letI := origin_source_isEmpty W (k ≫ secondProjectiveAdditionInclusion W) (v ≫ b) ho ha
    exact (isInitialOfIsEmpty (X := (C.pullback₁ l).X true)).hom_ext _ _

/-- The genuine left-unit law after every change of source. -/
theorem projectiveAddition_origin_left {T : Scheme.{u}}
    (l : T ⟶ pullback (structureMorphism W) (structureMorphism W))
    (b : T ⟶ Spec (CommRingCat.of A))
    (hw : l ≫ pullback.fst (structureMorphism W) (structureMorphism W) = b ≫ yOriginSection W) :
    l ≫ projectiveAddition W = l ≫ pullback.snd (structureMorphism W) (structureMorphism W) := by
  let C := globalAdditionOpenCover W
  apply Scheme.Cover.hom_ext (C.pullback₁ l)
  intro q
  change Bool at q
  cases q
  · let v := (C.pullback₁ l).f false
    let k := C.pullbackHom l false
    have hk : k ≫ atLeastOneAffineAdditionInclusion W = v ≫ l := C.pullbackHom_map l false
    have ho : k ≫ atLeastOneAffineAdditionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = (v ≫ b) ≫ yOriginSection W := by
      rw [← Category.assoc, hk]
      simpa only [Category.assoc] using! congrArg (fun f => v ≫ f) hw
    have hs := atLeastOneAffineAdditionSum_origin_left W k (v ≫ b) ho
    change v ≫ (l ≫ projectiveAddition W) = _
    calc
      _ = k ≫ atLeastOneAffineAdditionSum W := by rw [← Category.assoc, ← hk, Category.assoc, projectiveAddition_oneAffine]
      _ = k ≫ atLeastOneAffineAdditionInclusion W ≫
          pullback.snd (structureMorphism W) (structureMorphism W) := hs
      _ = _ := by rw [← Category.assoc, hk, Category.assoc]
  · let v := (C.pullback₁ l).f true
    let k := C.pullbackHom l true
    have hk : k ≫ bothInfinityOpenInclusion W = v ≫ l := C.pullbackHom_map l true
    have ho : k ≫ bothInfinityOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = (v ≫ b) ≫ yOriginSection W := by
      rw [← Category.assoc, hk]
      simpa only [Category.assoc] using! congrArg (fun f => v ≫ f) hw
    have hs := bothInfinitySum_origin_left W k (v ≫ b) ho
    change v ≫ (l ≫ projectiveAddition W) = _
    calc
      _ = k ≫ bothInfinitySum W := by rw [← Category.assoc, ← hk, Category.assoc, projectiveAddition_bothInfinity]
      _ = k ≫ bothInfinityOpenInclusion W ≫
          pullback.snd (structureMorphism W) (structureMorphism W) := hs
      _ = _ := by rw [← Category.assoc, hk, Category.assoc]

@[reassoc] theorem leftOriginPair_addition :
    leftOriginPair W ≫ projectiveAddition W = 𝟙 (projectiveScheme W) := by
  rw [projectiveAddition_origin_left W (leftOriginPair W) (structureMorphism W)
    (leftOriginPair_fst W), leftOriginPair_snd]

@[reassoc] theorem rightOriginPair_addition :
    rightOriginPair W ≫ projectiveAddition W = 𝟙 (projectiveScheme W) := by
  rw [rightOriginPair, Category.assoc, projectivePairSwap_addition, leftOriginPair_addition]

end VasiuICM.WeierstrassCubic
