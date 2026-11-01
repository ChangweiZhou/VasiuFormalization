import RequestProject.Vasiu.ActualFiniteSchemeCanonicalPairIdentification
import RequestProject.Vasiu.ActualLocalizedSwapSpecNaturality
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


def schemeSwapStageMap (a b : P) :=
  (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage).hom

def schemeSwapFullMap (_W : ActualFinitePairWitnesses R i P s A uP uPair hleft hright M)
    (a b : P) := (actualLocalizedFullSwapSpecIso R i (s b) (s a)).hom

theorem schemeSwapStage_left (a b : P) :
    W.schemeSwapStageMap D a b ≫ W.schemePairLeftBase D b a = W.schemePairRightBase D a b :=
  actualLocalizedStageSwapSpecIso_hom_left R i (s b) (s a) D.stage

theorem schemeSwapStage_right (a b : P) :
    W.schemeSwapStageMap D a b ≫ W.schemePairRightBase D b a = W.schemePairLeftBase D a b :=
  actualLocalizedStageSwapSpecIso_hom_right R i (s b) (s a) D.stage

theorem schemeSwapFull_left (a b : P) :
    W.schemeSwapFullMap a b ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s b) (s a))) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) :=
  actualLocalizedFullSwapSpecIso_hom_left R i (s b) (s a)

theorem schemeSwapFull_right (a b : P) :
    W.schemeSwapFullMap a b ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s b) (s a))) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) :=
  actualLocalizedFullSwapSpecIso_hom_right R i (s b) (s a)

theorem schemeSwapFull_square (a b : P) :
    W.schemePairFullMap D a b ≫ W.schemeSwapStageMap D a b =
      W.schemeSwapFullMap a b ≫ W.schemePairFullMap D b a :=
  actualLocalizedSwapSpec_full R i (s b) (s a) D.stage

theorem schemeSwap_source (a b : P) :
    W.schemeSwapFullMap a b ≫ uPair b a = uPair a b := by
  calc
    W.schemeSwapFullMap a b ≫ uPair b a =
      W.schemeSwapFullMap a b ≫
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s b) (s a))) ≫ uP b) :=
      congrArg (fun f => W.schemeSwapFullMap a b ≫ f) (hleft b a).symm
    _ = _ := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ uP b) (W.schemeSwapFull_left a b)).trans (hright a b))

def schemeSwapOriginalMap (a b : P) :=
  SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uPair b a)
    (W.schemeSwapFullMap a b) (W.schemeSwap_source a b)

theorem schemeSwapOriginalMap_ground (a b : P) :
    W.schemeSwapOriginalMap a b ≫ (A.baseChange (uPair b a)).hom =
      (A.baseChange (uPair a b)).hom ≫ W.schemeSwapFullMap a b := by
  simpa only [schemeSwapOriginalMap, AbelianSchemeCore.baseChange_hom,
    CommGroupSchemeOver.baseChange_hom] using
    originalRestriction_snd A.toCommGroupSchemeOver (uPair a b) (uPair b a)
      (W.schemeSwapFullMap a b) (W.schemeSwap_source a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
