import RequestProject.Vasiu.ActualTripleCyclicOriginalMap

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

theorem cycleOriginalMap_patchFirst (a b c : P) :
    cycleOriginalMap R i P s A uP uPair hleft hright a b c ≫
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
        (uTriple R i P s uPair b c a) (uP b) (fullFirst R i P s b c a)
        (uTriple_first R i P s uP uPair hleft b c a) =
    SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
      (uTriple R i P s uPair a b c) (uP b) (fullSecond R i P s a b c)
      (uTriple_second R i P s uP uPair hright a b c) := by
  exact originalRestriction_comp A.toCommGroupSchemeOver _ _ _ _ _ _ _ _ _
    (actualLocalizedFullCycleSpec_first R i (s a) (s b) (s c))

end VasiuICM.ActualTripleSource
