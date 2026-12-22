import RequestProject.Vasiu.WeierstrassCubicInverseGeometry
import RequestProject.Vasiu.WeierstrassCubicInverseAffineComparison
import RequestProject.Vasiu.WeierstrassCubicInverseBothInfinityComparison

/-! # Left and right inverse laws for the actual projective addition -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]

theorem projectiveInversePair_addition_of_affine_range {T : Scheme.{u}}
    (q : T ⟶ projectiveScheme W)
    (ha : ∀ p : T, q p ∈ (affineChartInclusion W).opensRange) :
    q ≫ projectiveInversePair W ≫ projectiveAddition W =
      q ≫ structureMorphism W ≫ yOriginSection W := by
  have hrange : Set.range (q ≫ projectiveInversePair W) ⊆ Set.range (affinePairOpenInclusion W) := by
    rintro _ ⟨p, rfl⟩
    exact Scheme.Hom.mem_opensRange.mp (projectiveInversePair_mem_affinePair W (q p) (ha p))
  let l := IsOpenImmersion.lift (affinePairOpenInclusion W) (q ≫ projectiveInversePair W) hrange
  have hl : l ≫ affinePairOpenInclusion W = q ≫ projectiveInversePair W :=
    IsOpenImmersion.lift_fac _ _ _
  have hn : l ≫ Spec.map (CommRingCat.ofHom (tangentPairRight W)) =
      l ≫ Spec.map (CommRingCat.ofHom (tangentPairLeft W)) ≫ affineNegation W := by
    apply (cancel_mono (affineChartInclusion W)).mp
    calc
      _ = l ≫ affinePairOpenInclusion W ≫
          pullback.snd (structureMorphism W) (structureMorphism W) := by
        rw [affinePairOpenInclusion_snd, Category.assoc]
      _ = q ≫ projectiveNegation W := by
        rw [← Category.assoc, hl, Category.assoc, projectiveInversePair_snd]
      _ = l ≫ affinePairOpenInclusion W ≫
          pullback.fst (structureMorphism W) (structureMorphism W) ≫ projectiveNegation W := by
        rw [← Category.assoc l, hl]
        simp only [Category.assoc, projectiveInversePair_fst_assoc, Category.id_comp]
      _ = _ := by
        simp only [Category.assoc, affinePairOpenInclusion_fst_assoc, projectiveNegation_affine]
  have hb : Spec.map (CommRingCat.ofHom (algebraMap A (SecantPairRing W))) =
      affinePairOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) ≫
        structureMorphism W := by
    rw [affinePairOpenInclusion_fst_assoc, affineChartInclusion_over, ← Spec.map_comp]
    rfl
  calc
    _ = l ≫ affinePairSum W := by
      rw [← Category.assoc, ← hl, Category.assoc, projectiveAddition_affine]
    _ = l ≫ Spec.map (CommRingCat.ofHom (algebraMap A (SecantPairRing W))) ≫ yOriginSection W :=
      affinePairSum_inverse W l hn
    _ = _ := by
      rw [hb]
      simpa only [Category.assoc, projectiveInversePair_fst_assoc, Category.id_comp] using!
        congrArg (fun a => a ≫ pullback.fst (structureMorphism W) (structureMorphism W) ≫
          structureMorphism W ≫ yOriginSection W) hl

/-- The constructed sum of P with its constructed negation is the actual origin. -/
@[reassoc] theorem projectiveInversePair_addition :
    projectiveInversePair W ≫ projectiveAddition W = structureMorphism W ≫ yOriginSection W := by
  apply (negationOpenCover W).hom_ext
  intro b
  change Bool at b
  cases b
  · change affineChartInclusion W ≫ (projectiveInversePair W ≫ projectiveAddition W) = _
    exact projectiveInversePair_addition_of_affine_range W (affineChartInclusion W)
      (fun p => Scheme.Hom.mem_opensRange.mpr ⟨p, rfl⟩)
  · change negationYInclusion W ≫ (projectiveInversePair W ≫ projectiveAddition W) = _
    let C := globalAdditionOpenCover W
    apply Scheme.Cover.hom_ext (C.pullback₁ (negationYInclusion W ≫ projectiveInversePair W))
    intro c
    change Bool at c
    cases c
    · let v := (C.pullback₁ (negationYInclusion W ≫ projectiveInversePair W)).f false
      let k := C.pullbackHom (negationYInclusion W ≫ projectiveInversePair W) false
      have hk : k ≫ atLeastOneAffineAdditionInclusion W =
          (v ≫ negationYInclusion W) ≫ projectiveInversePair W := by
        simpa only [Category.assoc] using! C.pullbackHom_map
          (negationYInclusion W ≫ projectiveInversePair W) false
      have hs := projectiveInversePair_addition_of_affine_range W (v ≫ negationYInclusion W)
        (inversePair_oneAffine_first_affine W _ k hk)
      simpa only [Category.assoc] using! hs
    · let v := (C.pullback₁ (negationYInclusion W ≫ projectiveInversePair W)).f true
      let k := C.pullbackHom (negationYInclusion W ≫ projectiveInversePair W) true
      have hk : k ≫ bothInfinityOpenInclusion W =
          (v ≫ negationYInclusion W) ≫ projectiveInversePair W := by
        simpa only [Category.assoc] using! C.pullbackHom_map
          (negationYInclusion W ≫ projectiveInversePair W) true
      have hf : k ≫ bothInfinityOpenInclusion W ≫
          pullback.fst (structureMorphism W) (structureMorphism W) = v ≫ negationYInclusion W := by
        rw [← Category.assoc, hk]
        simp only [Category.assoc, projectiveInversePair_fst, Category.comp_id]
      have hn : k ≫ bothInfinityOpenInclusion W ≫
          pullback.snd (structureMorphism W) (structureMorphism W) =
          v ≫ negationY W ≫ negationYInclusion W := by
        rw [← Category.assoc, hk]
        simp only [Category.assoc, projectiveInversePair_snd, projectiveNegation_y]
      have hs := bothInfinitySum_inverse W k v hf hn
      change v ≫ (negationYInclusion W ≫ (projectiveInversePair W ≫ projectiveAddition W)) = _
      calc
        _ = k ≫ bothInfinitySum W := by
          simpa only [Category.assoc, projectiveAddition_bothInfinity] using!
            (congrArg (fun a => a ≫ projectiveAddition W) hk).symm
        _ = _ := by
          rw [hs]
          simpa only [Category.assoc] using!
            congrArg (fun a => a ≫ structureMorphism W ≫ yOriginSection W) hf

/-- The actual ordered pair (-P,P), obtained by the genuine input swap. -/
def projectiveOppositeInversePair : projectiveScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  projectiveInversePair W ≫ projectivePairSwap W

@[reassoc (attr := simp)] theorem projectiveOppositeInversePair_fst :
    projectiveOppositeInversePair W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      projectiveNegation W := by
  simp only [projectiveOppositeInversePair, Category.assoc, projectivePairSwap,
    pullbackSymmetry_hom_comp_fst, projectiveInversePair_snd]

@[reassoc (attr := simp)] theorem projectiveOppositeInversePair_snd :
    projectiveOppositeInversePair W ≫ pullback.snd (structureMorphism W) (structureMorphism W) = 𝟙 _ := by
  simp only [projectiveOppositeInversePair, Category.assoc, projectivePairSwap,
    pullbackSymmetry_hom_comp_snd, projectiveInversePair_fst]

/-- The opposite inverse law follows from the checked global commutativity. -/
@[reassoc] theorem projectiveOppositeInversePair_addition :
    projectiveOppositeInversePair W ≫ projectiveAddition W =
      structureMorphism W ≫ yOriginSection W := by
  rw [projectiveOppositeInversePair, Category.assoc, projectivePairSwap_addition,
    projectiveInversePair_addition]

end VasiuICM.WeierstrassCubic
