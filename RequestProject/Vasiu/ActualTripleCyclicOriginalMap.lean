import RequestProject.Vasiu.ActualTripleCyclicSource
import RequestProject.Reuse.LiteralSchemeOverlapReadback

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualTripleSource
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (P : Type) (s : P → actualStageRing R i) {U : Scheme} (A : AbelianSchemeCore U)
  (uP : ∀ a, Spec (.of (actualLocalizedFullRing R i (s a))) ⟶ U)
  (uPair : ∀ a b, Spec (.of (actualLocalizedFullRing R i (s a*s b))) ⟶ U)
  (hleft : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
    uP a = uPair a b)
  (hright : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) ≫
    uP b = uPair a b)

def cycleOriginalMap (a b c : P) :=
  SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
    (uTriple R i P s uPair a b c) (uTriple R i P s uPair b c a)
    (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom
    (uTriple_cycle R i P s uP uPair hleft hright a b c)

theorem cycleOriginalMap_fst (a b c : P) :
    cycleOriginalMap R i P s A uP uPair hleft hright a b c ≫
      pullback.fst A.hom (uTriple R i P s uPair b c a) =
    pullback.fst A.hom (uTriple R i P s uPair a b c) :=
  originalRestriction_fst A.toCommGroupSchemeOver _ _ _ _

theorem cycleOriginalMap_snd (a b c : P) :
    cycleOriginalMap R i P s A uP uPair hleft hright a b c ≫
      pullback.snd A.hom (uTriple R i P s uPair b c a) =
    pullback.snd A.hom (uTriple R i P s uPair a b c) ≫
      (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom :=
  originalRestriction_snd A.toCommGroupSchemeOver _ _ _ _

theorem cycleOriginalMap_ground (a b c : P) :
    cycleOriginalMap R i P s A uP uPair hleft hright a b c ≫
      (A.baseChange (uTriple R i P s uPair b c a)).hom =
    (A.baseChange (uTriple R i P s uPair a b c)).hom ≫
      (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom := by
  exact cycleOriginalMap_snd R i P s A uP uPair hleft hright a b c

end VasiuICM.ActualTripleSource
