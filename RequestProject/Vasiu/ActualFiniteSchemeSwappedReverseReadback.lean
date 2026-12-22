import RequestProject.Vasiu.ActualFiniteSchemeSwappedReverseIso
import RequestProject.Reuse.GroundRouteReadback
import RequestProject.Reuse.LiteralDoublePullbackReadback

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {P : Type} [Fintype P] {s : P → actualStageRing R i}
  {U : Scheme} {A : AbelianSchemeCore U}
  {uP : ∀ a, Spec (.of (actualLocalizedFullRing R i (s a))) ⟶ U}
  {uPair : ∀ a b, Spec (.of (actualLocalizedFullRing R i (s a*s b))) ⟶ U}
  {hleft : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
    uP a = uPair a b}
  {hright : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) ≫
    uP b = uPair a b}
  {M : ∀ a, ActualLocalizedAbelianModel R i (s a) (A.baseChange (uP a))}
namespace ActualFinitePairWitnesses
variable (W : ActualFinitePairWitnesses R i P s A uP uPair hleft hright M)
  (D : W.CommonStage)


theorem schemeSwappedReverseIso_readback (a b : P) :
    W.schemePatchPairRightOriginalMap D a b ≫ (W.schemeSwappedReverseIso D a b).hom =
      W.schemePatchPairLeftOriginalMap D a b := by
  let r := W.schemeSwapOriginalMap a b
  have hr := W.schemeSwapOriginalMap_ground a b
  have hgLeft : (r ≫ W.schemePatchPairLeftOriginalMap D b a) ≫
      pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
        (W.schemePairLeftBase D b a) =
      ((A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b) ≫
        W.schemeSwapStageMap D a b := by
    rw [Category.assoc, W.schemePatchPairLeftOriginalMap_ground,
      ← Category.assoc, hr]
    simpa only [Category.assoc] using!
      congrArg (fun f => (A.baseChange (uPair a b)).hom ≫ f)
        (W.schemeSwapFull_square D a b).symm
  have hgRight : (r ≫ W.schemePatchPairRightOriginalMap D b a) ≫
      pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
        (W.schemePairRightBase D b a) =
      ((A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b) ≫
        W.schemeSwapStageMap D a b := by
    rw [Category.assoc, W.schemePatchPairRightOriginalMap_ground,
      ← Category.assoc, hr]
    simpa only [Category.assoc] using!
      congrArg (fun f => (A.baseChange (uPair a b)).hom ≫ f)
        (W.schemeSwapFull_square D a b).symm
  apply LiteralNormalizedOverlap.readback
    (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D b a) (W.schemePairRightBase D b a)
    (W.schemeSwapStageMap D a b)
    (W.schemePairRightBase D a b) (W.schemePairLeftBase D a b)
    (W.schemeSwapStage_left D a b) (W.schemeSwapStage_right D a b)
    (W.schemeCanonicalPairIso D b a) (W.schemeCanonicalPairIso_ground D b a)
    (r ≫ W.schemePatchPairLeftOriginalMap D b a)
    (r ≫ W.schemePatchPairRightOriginalMap D b a)
    ((A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b)
    hgLeft hgRight
  · simpa only [Category.assoc] using!
      congrArg (fun f => r ≫ f) (W.schemeCanonicalPairIso_patch_readback D b a)
  · apply literalDoublePullback_fst_eq (M b).model.hom
      (W.schemePatchBaseMap D b) (W.schemePairLeftBase D b a)
      (W.schemePairRightBase D a b)
    · have hc := originalRestriction_comp A.toCommGroupSchemeOver
        (uPair a b) (uPair b a) (uP b)
        (W.schemeSwapFullMap a b)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s b) (s a))))
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))))
        (W.schemeSwap_source a b) (hleft b a) (hright a b) (W.schemeSwapFull_left a b)
      simpa only [Category.assoc, r, schemeSwapOriginalMap,
        W.schemePatchPairLeftOriginalMap_original,
        W.schemePatchPairRightOriginalMap_original] using
        congrArg (fun f => f ≫ (M b).originalMap) hc
    · exact CategoryTheory.groundRouteReadback
        (r ≫ W.schemePatchPairLeftOriginalMap D b a)
        (pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
          (W.schemePairLeftBase D b a))
        (W.schemePatchPairRightOriginalMap D a b)
        (pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
          (W.schemePairRightBase D a b))
        ((A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b)
        (W.schemeSwapStageMap D a b) (W.schemePairLeftBase D b a)
        (W.schemePairRightBase D a b)
        hgLeft (W.schemePatchPairRightOriginalMap_ground D a b)
        (W.schemeSwapStage_left D a b)
  · apply literalDoublePullback_fst_eq (M a).model.hom
      (W.schemePatchBaseMap D a) (W.schemePairRightBase D b a)
      (W.schemePairLeftBase D a b)
    · have hc := originalRestriction_comp A.toCommGroupSchemeOver
        (uPair a b) (uPair b a) (uP a)
        (W.schemeSwapFullMap a b)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s b) (s a))))
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))))
        (W.schemeSwap_source a b) (hright b a) (hleft a b) (W.schemeSwapFull_right a b)
      simpa only [Category.assoc, r, schemeSwapOriginalMap,
        W.schemePatchPairRightOriginalMap_original,
        W.schemePatchPairLeftOriginalMap_original] using
        congrArg (fun f => f ≫ (M a).originalMap) hc
    · exact CategoryTheory.groundRouteReadback
        (r ≫ W.schemePatchPairRightOriginalMap D b a)
        (pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
          (W.schemePairRightBase D b a))
        (W.schemePatchPairLeftOriginalMap D a b)
        (pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
          (W.schemePairLeftBase D a b))
        ((A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b)
        (W.schemeSwapStageMap D a b) (W.schemePairRightBase D b a)
        (W.schemePairLeftBase D a b)
        hgRight (W.schemePatchPairLeftOriginalMap_ground D a b)
        (W.schemeSwapStage_right D a b)
  · exact (W.schemePatchPairRightOriginalMap_ground D a b).symm
  · exact (W.schemePatchPairLeftOriginalMap_ground D a b).symm

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
