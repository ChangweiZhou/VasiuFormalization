import RequestProject.Vasiu.ActualFiniteSchemeNativePairData
import RequestProject.Vasiu.ActualFiniteSchemePairLeftOriginalProjection
import RequestProject.Vasiu.ActualFiniteSchemePairRightOriginalProjection
import RequestProject.Vasiu.ActualFiniteSchemePairLeftGroundProjection
import RequestProject.Vasiu.ActualFiniteSchemePairRightGroundProjection
import RequestProject.Reuse.CyclicProjectionReadback
import RequestProject.Reuse.LiteralDoublePullbackReadback

/-! Literal native pair transition and its original-source certificates. -/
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




theorem schemeNativePairBaseIso_readback (a b : P) :
    W.schemePatchPairRightOriginalMap D a b ≫ (W.schemeNativePairBaseIso D a b).hom =
      W.schemeSwapOriginalMap a b ≫ W.schemePatchPairLeftOriginalMap D b a := by
  let r := W.schemeSwapOriginalMap a b
  have hb : W.schemePatchPairRightOriginalMap D a b ≫ pullback.snd _ _ ≫
      W.schemeSwapStageMap D a b =
      (r ≫ W.schemePatchPairLeftOriginalMap D b a) ≫ pullback.snd _ _ := by
    exact cyclic_ground_readback
      (W.schemePatchPairRightOriginalMap D a b)
      (W.schemePatchPairLeftOriginalMap D b a) _ _ _ _ r _ _ _ _
      (W.schemePatchPairRightOriginalMap_ground D a b)
      (W.schemePatchPairLeftOriginalMap_ground D b a)
      (W.schemeSwapOriginalMap_ground a b) (W.schemeSwapFull_square D a b)
  have hc := originalRestriction_comp A.toCommGroupSchemeOver
    (uPair a b) (uPair b a) (uP b)
    (W.schemeSwapFullMap a b)
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s b) (s a))))
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))))
    (W.schemeSwap_source a b) (hleft b a) (hright a b) (W.schemeSwapFull_left a b)
  have hx : W.schemePatchPairRightOriginalMap D a b ≫ pullback.fst _ _ ≫
      pullback.fst (M b).model.hom (W.schemePatchBaseMap D b) =
      (r ≫ W.schemePatchPairLeftOriginalMap D b a) ≫ pullback.fst _ _ ≫
      pullback.fst (M b).model.hom (W.schemePatchBaseMap D b) := by
    exact cyclic_original_readback
      (W.schemePatchPairRightOriginalMap D a b)
      (W.schemePatchPairLeftOriginalMap D b a) r _ _ _ _ _ (M b).originalMap
      (W.schemePatchPairRightOriginalMap_original D a b)
      (W.schemePatchPairLeftOriginalMap_original D b a) hc
  have hi : W.schemePatchPairRightOriginalMap D a b ≫ pullback.fst _ _ =
      (r ≫ W.schemePatchPairLeftOriginalMap D b a) ≫ pullback.fst _ _ := by
    apply literalDoublePullback_fst_eq (M b).model.hom (W.schemePatchBaseMap D b)
      (W.schemePairRightBase D a b) (W.schemePairLeftBase D b a)
      (W.schemePatchPairRightOriginalMap D a b)
      (r ≫ W.schemePatchPairLeftOriginalMap D b a) hx
    simpa only [Category.assoc, W.schemeSwapStage_left D a b] using!
      congrArg (fun f => f ≫ W.schemePairLeftBase D b a) hb
  exact literalBaseIsoRestriction_readback _ _ _ _ _ _ _ hi hb

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePairBaseIso_readback
