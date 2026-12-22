import RequestProject.Vasiu.ActualFiniteSchemeDiagonalLegs
import RequestProject.Reuse.LiteralDiagonalPullbackUniqueness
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


/-- The actual diagonal overlap comparison is the equality-induced identity
comparison on its literal pullbacks, not an arbitrary automorphism. -/
theorem schemeCanonicalDiagonalIso_eq (a : P) :
    W.schemeCanonicalPairIso D a a =
      pullback.congrHom
        (rfl : pullback.snd (M a).model.hom (W.schemePatchBaseMap D a) = _)
        (W.schemeDiagonalStageLeg_eq D a) := by
  letI := W.schemePatchPairLeftOriginalMap_epi D a a
  have ht := (W.schemePatchPairLeftOriginalMap_ground D a a).trans
    (W.schemePatchPairRightOriginalMap_ground D a a).symm
  have hx := (W.schemePatchPairLeftOriginalMap_original D a a).trans
    ((congrArg (fun f => f ≫ (M a).originalMap) (W.schemeDiagonalRestriction_eq a)).trans
      (W.schemePatchPairRightOriginalMap_original D a a).symm)
  have hb : W.schemePatchPairLeftOriginalMap D a a ≫
      pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
        (W.schemePairLeftBase D a a) ≫ W.schemePairLeftBase D a a =
      W.schemePatchPairRightOriginalMap D a a ≫
      pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
        (W.schemePairRightBase D a a) ≫ W.schemePairRightBase D a a := by
    have h0 := congrArg (fun f => f ≫ W.schemePairLeftBase D a a) ht
    have h1 := congrArg (fun f =>
      (W.schemePatchPairRightOriginalMap D a a ≫
        pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
          (W.schemePairRightBase D a a)) ≫ f) (W.schemeDiagonalStageLeg_eq D a)
    simpa only [Category.assoc] using! h0.trans h1
  exact LiteralNormalization.diagonal_iso_eq_congrHom
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D a a) (W.schemePairRightBase D a a)
    (W.schemeDiagonalStageLeg_eq D a)
    (W.schemePatchPairLeftOriginalMap D a a) (W.schemePatchPairRightOriginalMap D a a)
    (literalDoublePullback_fst_eq (M a).model.hom (W.schemePatchBaseMap D a)
      (W.schemePairLeftBase D a a) (W.schemePairRightBase D a a)
      (W.schemePatchPairLeftOriginalMap D a a) (W.schemePatchPairRightOriginalMap D a a) hx hb)
    ht (W.schemeCanonicalPairIso D a a) (W.schemeCanonicalPairIso_patch_readback D a a)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
