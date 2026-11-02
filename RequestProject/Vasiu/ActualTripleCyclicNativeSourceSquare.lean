import RequestProject.Vasiu.ActualTripleCyclicOriginalMap
import RequestProject.Vasiu.ActualLocalizedCycleSpecPairLegs
import RequestProject.Reuse.LiteralRestrictionReadback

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

include hleft hright in
/-- Source-only swap compatibility, independent of finite model data. -/
theorem nativePairSwap_source (a b : P) :
    (actualLocalizedFullSwapSpecIso R i (s b) (s a)).hom ≫ uPair b a = uPair a b := by
  calc
    _ = (actualLocalizedFullSwapSpecIso R i (s b) (s a)).hom ≫
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s b) (s a))) ≫ uP b) :=
      congrArg (fun f => (actualLocalizedFullSwapSpecIso R i (s b) (s a)).hom ≫ f)
        (hleft b a).symm
    _ = _ := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ uP b)
        (actualLocalizedFullSwapSpecIso_hom_left R i (s b) (s a))).trans (hright a b))

/-- The native triple leg square on the SAME original A, before any model maps. -/
theorem cycleOriginalMap_nativePair_square (a b c : P) :
    cycleOriginalMap R i P s A uP uPair hleft hright a b c ≫
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
        (uTriple R i P s uPair b c a) (uPair b a)
        (fullPair13 R i P s b c a)
        (uTriple_pair13 R i P s uP uPair hleft b c a) =
    SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
      (uTriple R i P s uPair a b c) (uPair a b)
      (fullPair12 R i P s a b c)
      (uTriple_pair12 R i P s uPair a b c) ≫
    SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
      (uPair a b) (uPair b a)
      (actualLocalizedFullSwapSpecIso R i (s b) (s a)).hom
      (nativePairSwap_source R i P s uP uPair hleft hright a b) := by
  exact originalRestriction_square A.toCommGroupSchemeOver
    (uTriple R i P s uPair a b c) (uTriple R i P s uPair b c a)
    (uPair a b) (uPair b a)
    (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom
    (fullPair13 R i P s b c a) (fullPair12 R i P s a b c)
    (actualLocalizedFullSwapSpecIso R i (s b) (s a)).hom
    (uTriple_cycle R i P s uP uPair hleft hright a b c)
    (uTriple_pair13 R i P s uP uPair hleft b c a)
    (uTriple_pair12 R i P s uPair a b c)
    (nativePairSwap_source R i P s uP uPair hleft hright a b)
    (actualLocalizedFullCycleSpec_pair13 R i (s a) (s b) (s c))

end VasiuICM.ActualTripleSource
