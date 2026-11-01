import RequestProject.Vasiu.ActualFiniteSchemeCanonicalPairIdentification
import RequestProject.Vasiu.ActualLocalizedSquareLegs
import RequestProject.Reuse.LiteralSchemeOverlapReadback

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


theorem schemeDiagonalStageLeg_eq (a : P) :
    W.schemePairLeftBase D a a = W.schemePairRightBase D a a :=
  congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    ((actualLocalizedStageSquare_left R i (s a) D.stage).symm.trans
      (actualLocalizedStageSquare_right R i (s a) D.stage))

include W in
theorem schemeDiagonalFullLeg_eq (a : P) :
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s a))) =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s a))) :=
  congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    ((actualLocalizedFullSquare_left R i (s a)).symm.trans
      (actualLocalizedFullSquare_right R i (s a)))

include W in
theorem schemeDiagonalRestriction_eq (a : P) :
    SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a a) (uP a)
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s a))))
      (hleft a a) =
    SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a a) (uP a)
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s a))))
      (hright a a) := by
  apply pullback.hom_ext
  · exact (originalRestriction_fst _ _ _ _ _).trans (originalRestriction_fst _ _ _ _ _).symm
  · exact (originalRestriction_snd _ _ _ _ _).trans
      ((congrArg (fun f => pullback.snd A.hom (uPair a a) ≫ f)
        (W.schemeDiagonalFullLeg_eq a)).trans (originalRestriction_snd _ _ _ _ _).symm)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
