import RequestProject.Vasiu.ActualFiniteSinglePatchFullReadbacks
import RequestProject.Vasiu.ActualFiniteSchemePairLeftOriginalProjection
import RequestProject.Vasiu.ActualFiniteSchemePairLeftGroundProjection
import RequestProject.Vasiu.ActualLocalizedProductRestrictionSquares

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Opaque small receiver: compare the two literal maps to the single patch. -/
theorem pairProjection_eq_restriction_patch
    {X C E F Y Z : Scheme} (p : X ⟶ C) (d : E ⟶ C) (l : F ⟶ E)
    (Q : Y ⟶ pullback (pullback.snd p d) l) (r : Y ⟶ Z)
    (P : Z ⟶ pullback p d) (o : Z ⟶ X) (a : Y ⟶ F) (z : Z ⟶ E)
    (hQf : Q ≫ pullback.fst _ _ ≫ pullback.fst p d = r ≫ o)
    (hQg : Q ≫ pullback.snd _ _ = a)
    (hPf : P ≫ pullback.fst p d = o) (hPg : P ≫ pullback.snd p d = z)
    (hs : a ≫ l = r ≫ z) :
    Q ≫ pullback.fst (pullback.snd p d) l = r ≫ P := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, hPf] using! hQf
  · calc
      (Q ≫ pullback.fst _ _) ≫ pullback.snd p d =
          (Q ≫ pullback.snd (pullback.snd p d) l) ≫ l := by
            rw [Category.assoc, pullback.condition, ← Category.assoc]
      _ = a ≫ l := congrArg (fun f => f ≫ l) hQg
      _ = r ≫ z := hs
      _ = (r ≫ P) ≫ pullback.snd p d := by rw [Category.assoc, hPg]

end VasiuICM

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


theorem schemePatchPairLeftOriginalMap_inclusion (a b : P) :
    W.schemePatchPairLeftOriginalMap D a b ≫ W.schemeNativeOverlapInclusion D a b =
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP a)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))))
        (hleft a b) ≫ W.schemePatchOriginalMap D a := by
  let r := SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP a)
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))))
    (hleft a b)
  have hr : r ≫ (A.baseChange (uP a)).hom =
      (A.baseChange (uPair a b)).hom ≫
        Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) := by
    exact (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver
      (uPair a b) (uP a)
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))))
      (hleft a b)).over
  have hs : W.schemePairFullMap D a b ≫ W.schemePairLeftBase D a b =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
        W.schemePatchFullMap D a := by
    exact (actualLocalizedProductLeft_isPullback R i (s a) (s b) D.stage).w
  have hground : ((A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b) ≫
      W.schemePairLeftBase D a b =
      r ≫ ((A.baseChange (uP a)).hom ≫ W.schemePatchFullMap D a) := by
    rw [Category.assoc, hs, ← Category.assoc, ← hr, Category.assoc]
  exact pairProjection_eq_restriction_patch
    (M a).model.hom (W.schemePatchBaseMap D a) (W.schemePairLeftBase D a b)
    (W.schemePatchPairLeftOriginalMap D a b) r (W.schemePatchOriginalMap D a)
    (M a).originalMap
    ((A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b)
    ((A.baseChange (uP a)).hom ≫ W.schemePatchFullMap D a)
    (W.schemePatchPairLeftOriginalMap_original D a b)
    (W.schemePatchPairLeftOriginalMap_ground D a b)
    (W.schemePatchOriginalMap_original D a)
    (W.schemePatchOriginalMap_ground D a) hground

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.pairProjection_eq_restriction_patch
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePatchPairLeftOriginalMap_inclusion
