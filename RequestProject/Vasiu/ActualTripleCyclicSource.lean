import RequestProject.Vasiu.ActualFiniteTripleSourceLegs
import RequestProject.Vasiu.ActualLocalizedCycleSpecPatchLegs

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualTripleSource
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (P : Type) (s : P → actualStageRing R i) {U : Scheme}
  (uP : ∀ a, Spec (.of (actualLocalizedFullRing R i (s a))) ⟶ U)
  (uPair : ∀ a b, Spec (.of (actualLocalizedFullRing R i (s a*s b))) ⟶ U)
  (hleft : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
    uP a = uPair a b)
  (hright : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) ≫
    uP b = uPair a b)

include hleft hright in
/-- Cyclic relabelling preserves the same original structure morphism. -/
theorem uTriple_cycle (a b c : P) :
    (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom ≫
      uTriple R i P s uPair b c a = uTriple R i P s uPair a b c := by
  have hleg : (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom ≫
      fullFirst R i P s b c a = fullSecond R i P s a b c :=
    actualLocalizedFullCycleSpec_first R i (s a) (s b) (s c)
  calc
    _ = (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom ≫
        (fullFirst R i P s b c a ≫ uP b) :=
      congrArg (fun f => (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom ≫ f)
        (uTriple_first R i P s uP uPair hleft b c a).symm
    _ = fullSecond R i P s a b c ≫ uP b :=
      (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ uP b) hleg)
    _ = _ := uTriple_second R i P s uP uPair hright a b c

end VasiuICM.ActualTripleSource
