import RequestProject.Vasiu.WeierstrassCubicGlobalAdditionCoverage
import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapGeometry
import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapAgreement
import RequestProject.Vasiu.WeierstrassCubicBothInfinityFirstOverlapGeometry
import RequestProject.Vasiu.WeierstrassCubicBothInfinityFirstOverlapAgreement

/-! # Addition on the original relative projective square

The two actual addition domains cover the square. Compatibility is proved on
its two actual affine-input overlaps with the both-infinite chart, using their
constructed pullbacks and coordinate identities. No output agreement is an
input to the final construction.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private def globalAdditionChart : Bool → Scheme.{u}
  | false => atLeastOneAffineAdditionScheme W
  | true => bothInfinityScheme W
private def globalAdditionChartInclusion : ∀ i, globalAdditionChart W i ⟶
    pullback (structureMorphism W) (structureMorphism W)
  | false => atLeastOneAffineAdditionInclusion W
  | true => bothInfinityOpenInclusion W

def globalAdditionOpenCover :
    (pullback (structureMorphism W) (structureMorphism W)).OpenCover where
  I₀ := Bool
  X := globalAdditionChart W
  f := globalAdditionChartInclusion W
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro p
      have hp : p ∈ atLeastOneAffineAdditionOpen W ⊔ (bothInfinityOpenInclusion W).opensRange := by
        rw [globalAdditionDomains_sup_eq_top]
        trivial
      rcases hp with h | h
      · have h' : p ∈ (atLeastOneAffineAdditionInclusion W).opensRange := by
          simpa only [atLeastOneAffineAdditionInclusion, Scheme.Opens.opensRange_ι] using! h
        obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp h'
        exact ⟨false, q, hq⟩
      · obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp h
        exact ⟨true, q, hq⟩
    · intro i
      cases i <;> dsimp only [globalAdditionChartInclusion] <;> infer_instance

variable [W.IsElliptic]

theorem bothInfinitySecondAffine_firstProjective_sum :
    bothInfinitySecondAffineInclusion W ≫ bothInfinitySum W =
      bothInfinitySecondAffineToFirstProjective W ≫ firstProjectiveAdditionSum W := by
  rw [bothInfinitySecondAffineToFirstProjective, Category.assoc, firstProjectiveAdditionSum_YZ]
  exact bothInfinitySecondAffine_sum W

theorem bothInfinityFirstAffine_secondProjective_sum :
    bothInfinityFirstAffineInclusion W ≫ bothInfinitySum W =
      bothInfinityFirstAffineToSecondProjective W ≫ secondProjectiveAdditionSum W := by
  rw [secondProjectiveAdditionSum, ← Category.assoc,
    bothInfinityFirstAffineToSecondProjective_toFirst, Category.assoc,
    firstProjectiveAdditionSum_YZ]
  exact bothInfinityFirstAffine_sum W

/-- The actual sums agree after any common restriction to their two domains. -/
theorem oneAffine_bothInfinity_agreement {T : Scheme.{u}}
    (l : T ⟶ atLeastOneAffineAdditionScheme W) (r : T ⟶ bothInfinityScheme W)
    (hw : l ≫ atLeastOneAffineAdditionInclusion W = r ≫ bothInfinityOpenInclusion W) :
    l ≫ atLeastOneAffineAdditionSum W = r ≫ bothInfinitySum W := by
  let C := TwoOpenUnion.cover (firstProjectiveAdditionInclusion W) (secondProjectiveAdditionInclusion W)
  apply Scheme.Cover.hom_ext (C.pullback₁ l)
  intro b
  change Bool at b
  cases b
  · let v := (C.pullback₁ l).f false
    let k := C.pullbackHom l false
    have hk : k ≫ firstProjectiveToAtLeastOneAffine W = v ≫ l := C.pullbackHom_map l false
    have hs : (v ≫ r) ≫ bothInfinityOpenInclusion W = k ≫ firstProjectiveAdditionInclusion W := by
      calc
        (v ≫ r) ≫ bothInfinityOpenInclusion W = v ≫ (l ≫ atLeastOneAffineAdditionInclusion W) := by
          rw [Category.assoc, ← hw]
        _ = (k ≫ firstProjectiveToAtLeastOneAffine W) ≫ atLeastOneAffineAdditionInclusion W := by
          rw [hk, Category.assoc]
        _ = k ≫ firstProjectiveAdditionInclusion W := by simp only [Category.assoc, firstProjectiveToAtLeastOneAffine_inclusion]
    have hc := TwoOpenUnion.agreement (bothInfinityOpenInclusion W) (firstProjectiveAdditionInclusion W)
      (bothInfinitySecondAffine_isPullback_firstProjective W)
      (bothInfinitySum W) (firstProjectiveAdditionSum W)
      (bothInfinitySecondAffine_firstProjective_sum W) (v ≫ r) k hs
    change v ≫ (l ≫ atLeastOneAffineAdditionSum W) = v ≫ (r ≫ bothInfinitySum W)
    calc
      _ = k ≫ firstProjectiveAdditionSum W := by
        rw [← Category.assoc, ← hk, Category.assoc, atLeastOneAffineAdditionSum_first]
      _ = _ := by simpa only [Category.assoc] using! hc.symm
  · let v := (C.pullback₁ l).f true
    let k := C.pullbackHom l true
    have hk : k ≫ secondProjectiveToAtLeastOneAffine W = v ≫ l := C.pullbackHom_map l true
    have hs : (v ≫ r) ≫ bothInfinityOpenInclusion W = k ≫ secondProjectiveAdditionInclusion W := by
      calc
        (v ≫ r) ≫ bothInfinityOpenInclusion W = v ≫ (l ≫ atLeastOneAffineAdditionInclusion W) := by
          rw [Category.assoc, ← hw]
        _ = (k ≫ secondProjectiveToAtLeastOneAffine W) ≫ atLeastOneAffineAdditionInclusion W := by
          rw [hk, Category.assoc]
        _ = k ≫ secondProjectiveAdditionInclusion W := by simp only [Category.assoc, secondProjectiveToAtLeastOneAffine_inclusion]
    have hc := TwoOpenUnion.agreement (bothInfinityOpenInclusion W) (secondProjectiveAdditionInclusion W)
      (bothInfinityFirstAffine_isPullback_secondProjective W)
      (bothInfinitySum W) (secondProjectiveAdditionSum W)
      (bothInfinityFirstAffine_secondProjective_sum W) (v ≫ r) k hs
    change v ≫ (l ≫ atLeastOneAffineAdditionSum W) = v ≫ (r ≫ bothInfinitySum W)
    calc
      _ = k ≫ secondProjectiveAdditionSum W := by
        rw [← Category.assoc, ← hk, Category.assoc, atLeastOneAffineAdditionSum_second]
      _ = _ := by simpa only [Category.assoc] using! hc.symm

private def globalAdditionChartSum : ∀ i, (globalAdditionOpenCover W).X i ⟶ projectiveScheme W
  | false => atLeastOneAffineAdditionSum W
  | true => bothInfinitySum W

private theorem globalAdditionChartSum_compatible :
    ∀ i j, pullback.fst ((globalAdditionOpenCover W).f i) ((globalAdditionOpenCover W).f j) ≫
        globalAdditionChartSum W i =
      pullback.snd _ _ ≫ globalAdditionChartSum W j := by
  intro i j
  cases i <;> cases j
  · change pullback.fst (atLeastOneAffineAdditionInclusion W) (atLeastOneAffineAdditionInclusion W) ≫
        atLeastOneAffineAdditionSum W = pullback.snd _ _ ≫ atLeastOneAffineAdditionSum W
    rw [fst_eq_snd_of_mono_eq]
  · exact oneAffine_bothInfinity_agreement W _ _ (pullback.condition)
  · exact (oneAffine_bothInfinity_agreement W _ _ (pullback.condition.symm)).symm
  · change pullback.fst (bothInfinityOpenInclusion W) (bothInfinityOpenInclusion W) ≫
        bothInfinitySum W = pullback.snd _ _ ≫ bothInfinitySum W
    rw [fst_eq_snd_of_mono_eq]

/-- The constructed global addition morphism on the original projective cubic. -/
def projectiveAddition : pullback (structureMorphism W) (structureMorphism W) ⟶ projectiveScheme W :=
  (globalAdditionOpenCover W).glueMorphisms (globalAdditionChartSum W) (globalAdditionChartSum_compatible W)

@[reassoc (attr := simp)] theorem projectiveAddition_oneAffine :
    atLeastOneAffineAdditionInclusion W ≫ projectiveAddition W = atLeastOneAffineAdditionSum W :=
  (globalAdditionOpenCover W).ι_glueMorphisms _ _ false

@[reassoc (attr := simp)] theorem projectiveAddition_bothInfinity :
    bothInfinityOpenInclusion W ≫ projectiveAddition W = bothInfinitySum W :=
  (globalAdditionOpenCover W).ι_glueMorphisms _ _ true

@[reassoc] theorem projectiveAddition_first :
    firstProjectiveAdditionInclusion W ≫ projectiveAddition W = firstProjectiveAdditionSum W := by
  rw [← firstProjectiveToAtLeastOneAffine_inclusion W, Category.assoc,
    projectiveAddition_oneAffine, atLeastOneAffineAdditionSum_first]

@[reassoc] theorem projectiveAddition_second :
    secondProjectiveAdditionInclusion W ≫ projectiveAddition W = secondProjectiveAdditionSum W := by
  rw [← secondProjectiveToAtLeastOneAffine_inclusion W, Category.assoc,
    projectiveAddition_oneAffine, atLeastOneAffineAdditionSum_second]

@[reassoc] theorem projectiveAddition_affine :
    affinePairOpenInclusion W ≫ projectiveAddition W = affinePairSum W := by
  rw [← affinePairToFirstProjective_inclusion W, Category.assoc,
    projectiveAddition_first, firstProjectiveAdditionSum_ZZ]

@[reassoc] theorem projectiveAddition_origin :
    bothInfinityOriginPair W ≫ projectiveAddition W = yOriginSection W := by
  rw [← bothInfinityOriginLift_factor W, Category.assoc,
    projectiveAddition_bothInfinity, bothInfinityOriginLift_sum]

@[reassoc] theorem projectiveAddition_over :
    projectiveAddition W ≫ structureMorphism W =
      pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W := by
  apply (globalAdditionOpenCover W).hom_ext
  intro b
  cases b
  · change atLeastOneAffineAdditionInclusion W ≫ (projectiveAddition W ≫ structureMorphism W) = _
    rw [← Category.assoc, projectiveAddition_oneAffine, atLeastOneAffineAdditionSum_over]
    rfl
  · change bothInfinityOpenInclusion W ≫ (projectiveAddition W ≫ structureMorphism W) = _
    rw [← Category.assoc, projectiveAddition_bothInfinity, bothInfinitySum_over]
    rfl

theorem projectiveAddition_unique
    (f : pullback (structureMorphism W) (structureMorphism W) ⟶ projectiveScheme W)
    (ha : atLeastOneAffineAdditionInclusion W ≫ f = atLeastOneAffineAdditionSum W)
    (hb : bothInfinityOpenInclusion W ≫ f = bothInfinitySum W) : f = projectiveAddition W := by
  apply (globalAdditionOpenCover W).hom_ext
  intro b
  cases b
  · change atLeastOneAffineAdditionInclusion W ≫ f = atLeastOneAffineAdditionInclusion W ≫ projectiveAddition W
    rw [ha, projectiveAddition_oneAffine]
  · change bothInfinityOpenInclusion W ≫ f = bothInfinityOpenInclusion W ≫ projectiveAddition W
    rw [hb, projectiveAddition_bothInfinity]

end VasiuICM.WeierstrassCubic
