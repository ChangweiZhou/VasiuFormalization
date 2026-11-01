import RequestProject.Vasiu.ActualFiniteTripleScalarSource

/- Source readbacks for the three selected literal
single-patch routes from the fixed triple localization. -/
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

include hleft in
 theorem uTriple_first (a b c : P) :
    fullFirst R i P s a b c ≫ uP a = uTriple R i P s uPair a b c := by
  dsimp only [fullFirst,uTriple]
  rw [Category.assoc,hleft a b]

include hright in
 theorem uTriple_second (a b c : P) :
    fullSecond R i P s a b c ≫ uP b = uTriple R i P s uPair a b c := by
  dsimp only [fullSecond,uTriple]
  rw [Category.assoc,hright a b]

include hleft hright in
 theorem uTriple_third (a b c : P) :
    fullThird R i P s a b c ≫ uP c = uTriple R i P s uPair a b c := by
  dsimp only [fullThird]
  rw [Category.assoc,hright a c]
  exact uTriple_pair13 R i P s uP uPair hleft a b c

end VasiuICM.ActualTripleSource
#print axioms VasiuICM.ActualTripleSource.uTriple_first
#print axioms VasiuICM.ActualTripleSource.uTriple_second
#print axioms VasiuICM.ActualTripleSource.uTriple_third
