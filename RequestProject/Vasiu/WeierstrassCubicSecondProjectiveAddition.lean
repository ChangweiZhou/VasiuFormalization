import RequestProject.Vasiu.WeierstrassCubicFirstProjectiveAddition
import RequestProject.Vasiu.WeierstrassCubicAffinePairSwap

/-! # The opposite projective-input domain and its actual affine intersection

Pull back the first-projective addition domain along the genuine symmetry of
the relative projective square. The new sum is a transported morphism. Its
affine restriction is literally the swapped old affine sum; no commutativity
of addition is used in this file.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

instance secondProjectiveSwap_isIso : IsIso (projectivePairSwap W) := by
  dsimp only [projectivePairSwap]
  infer_instance

def secondProjectiveAdditionOpen :
    (pullback (structureMorphism W) (structureMorphism W)).Opens :=
  projectivePairSwap W ⁻¹ᵁ firstProjectiveAdditionOpen W

theorem secondProjectiveAdditionOpen_eq_firstAffine :
    secondProjectiveAdditionOpen W =
      pullback.fst (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (affineChartInclusion W).opensRange := by
  rw [secondProjectiveAdditionOpen, firstProjectiveAdditionOpen_eq_secondAffine,
    ← Scheme.Hom.comp_preimage]
  simp only [projectivePairSwap, pullbackSymmetry_hom_comp_snd]

def secondProjectiveAdditionScheme : Scheme := (secondProjectiveAdditionOpen W).toScheme

def secondProjectiveAdditionInclusion : secondProjectiveAdditionScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) := (secondProjectiveAdditionOpen W).ι

instance secondProjectiveAdditionInclusion_isOpenImmersion :
    IsOpenImmersion (secondProjectiveAdditionInclusion W) := by
  dsimp only [secondProjectiveAdditionInclusion]
  infer_instance

def secondProjectiveToFirst : secondProjectiveAdditionScheme W ⟶ firstProjectiveAdditionScheme W :=
  ((projectivePairSwap W).preimageIso (firstProjectiveAdditionOpen W)).hom

instance secondProjectiveToFirst_isIso : IsIso (secondProjectiveToFirst W) := by
  dsimp only [secondProjectiveToFirst]
  infer_instance

@[reassoc (attr := simp)] theorem secondProjectiveToFirst_inclusion :
    secondProjectiveToFirst W ≫ firstProjectiveAdditionInclusion W =
      secondProjectiveAdditionInclusion W ≫ projectivePairSwap W :=
  Scheme.Hom.preimageIso_hom_ι _ _

def affinePairToSecondProjective : Spec (CommRingCat.of (SecantPairRing W)) ⟶
    secondProjectiveAdditionScheme W :=
  IsOpenImmersion.lift (secondProjectiveAdditionInclusion W) (affinePairOpenInclusion W) (by
    change Set.range (affinePairOpenInclusion W) ⊆ Set.range (secondProjectiveAdditionOpen W).ι
    rw [Scheme.Opens.range_ι]
    change (affinePairOpenInclusion W).opensRange ≤ secondProjectiveAdditionOpen W
    rw [affinePairOpenInclusion_opensRange, secondProjectiveAdditionOpen_eq_firstAffine]
    exact inf_le_left)

instance affinePairToSecondProjective_isOpenImmersion :
    IsOpenImmersion (affinePairToSecondProjective W) := by
  dsimp only [affinePairToSecondProjective]
  infer_instance

instance affinePairToFirstProjective_isOpenImmersion :
    IsOpenImmersion (affinePairToFirstProjective W) := by
  dsimp only [affinePairToFirstProjective]
  infer_instance

@[reassoc (attr := simp)] theorem affinePairToSecondProjective_inclusion :
    affinePairToSecondProjective W ≫ secondProjectiveAdditionInclusion W =
      affinePairOpenInclusion W := IsOpenImmersion.lift_fac _ _ _

/-- On the actual affine-pair object, the restricted geometric swap is exactly
the tensor-factor swap already used by the affine construction. -/
theorem affinePairToSecondProjective_toFirst :
    affinePairToSecondProjective W ≫ secondProjectiveToFirst W =
      affinePairSwap W ≫ affinePairToFirstProjective W := by
  apply (cancel_mono (firstProjectiveAdditionInclusion W)).mp
  simp only [Category.assoc, secondProjectiveToFirst_inclusion,
    affinePairToSecondProjective_inclusion_assoc, affinePairToFirstProjective_inclusion]
  exact (affinePairSwap_inclusion W).symm

/-- The intersection of the two projection-preimage domains is the actual
affine-pair open, identified using the tensor-product inclusion. -/
theorem projectiveAdditionDomains_inf :
    firstProjectiveAdditionOpen W ⊓ secondProjectiveAdditionOpen W =
      (affinePairOpenInclusion W).opensRange := by
  rw [firstProjectiveAdditionOpen_eq_secondAffine, secondProjectiveAdditionOpen_eq_firstAffine,
    affinePairOpenInclusion_opensRange]
  exact inf_comm _ _

theorem firstProjective_preimage_second :
    firstProjectiveAdditionInclusion W ⁻¹ᵁ (secondProjectiveAdditionInclusion W).opensRange =
      (affinePairToFirstProjective W).opensRange := by
  have hc : (affinePairToFirstProjective W ≫ firstProjectiveAdditionInclusion W).opensRange =
      (affinePairOpenInclusion W).opensRange := by
    apply SetLike.coe_injective
    change Set.range _ = Set.range _
    rw [affinePairToFirstProjective_inclusion]
  rw [Scheme.Hom.opensRange_comp] at hc
  have hp := congrArg (fun U => firstProjectiveAdditionInclusion W ⁻¹ᵁ U) hc
  simp only [Scheme.Hom.preimage_image_eq] at hp
  have hfirst : firstProjectiveAdditionInclusion W ⁻¹ᵁ firstProjectiveAdditionOpen W = ⊤ := by
    change (firstProjectiveAdditionOpen W).ι ⁻¹ᵁ firstProjectiveAdditionOpen W = ⊤
    simpa only [Scheme.Opens.opensRange_ι] using!
      Scheme.Hom.preimage_opensRange (firstProjectiveAdditionOpen W).ι
  have hsecond : (secondProjectiveAdditionInclusion W).opensRange = secondProjectiveAdditionOpen W :=
    Scheme.Opens.opensRange_ι _
  rw [hsecond]
  rw [← projectiveAdditionDomains_inf, Scheme.Hom.preimage_inf, hfirst, top_inf_eq] at hp
  exact hp.symm

/-- The original Spec of the affine-pair tensor ring is the categorical
intersection of the two projective-input domains. -/
theorem projectiveAdditionDomains_isPullback :
    IsPullback (affinePairToFirstProjective W) (affinePairToSecondProjective W)
      (firstProjectiveAdditionInclusion W) (secondProjectiveAdditionInclusion W) :=
  (IsOpenImmersion.isPullback (affinePairToSecondProjective W) (affinePairToFirstProjective W)
    (secondProjectiveAdditionInclusion W) (firstProjectiveAdditionInclusion W)
    ((affinePairToFirstProjective_inclusion W).trans (affinePairToSecondProjective_inclusion W).symm)
    (firstProjective_preimage_second W)).flip

variable [W.IsElliptic]

def secondProjectiveAdditionSum : secondProjectiveAdditionScheme W ⟶ projectiveScheme W :=
  secondProjectiveToFirst W ≫ firstProjectiveAdditionSum W

/-- The affine restriction is proved before using any commutativity theorem. -/
@[reassoc] theorem secondProjectiveAdditionSum_ZZ_swapped :
    affinePairToSecondProjective W ≫ secondProjectiveAdditionSum W =
      affinePairSwap W ≫ affinePairSum W := by
  rw [secondProjectiveAdditionSum, ← Category.assoc, affinePairToSecondProjective_toFirst,
    Category.assoc, firstProjectiveAdditionSum_ZZ]

@[reassoc] theorem secondProjectiveAdditionSum_over :
    secondProjectiveAdditionSum W ≫ structureMorphism W =
      secondProjectiveAdditionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W := by
  simp only [secondProjectiveAdditionSum, Category.assoc, firstProjectiveAdditionSum_over,
    secondProjectiveToFirst_inclusion_assoc, projectivePairSwap,
    pullbackSymmetry_hom_comp_fst_assoc]
  exact congrArg (fun k => secondProjectiveAdditionInclusion W ≫ k)
    (pullback.condition (f := structureMorphism W) (g := structureMorphism W)).symm

end VasiuICM.WeierstrassCubic
