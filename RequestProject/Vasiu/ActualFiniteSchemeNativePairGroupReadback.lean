import RequestProject.Vasiu.ActualFiniteSchemeCanonicalPairReadback
import RequestProject.Vasiu.ActualFiniteSchemeNativePairData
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





run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativePairBaseGroupReadback"
def schemeNativePairBaseGroupReadback (a b : P) :
    Readback ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairRightBase D a b)) ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)) (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage).hom (W.schemeNativePairBaseIso D a b).hom :=
  literalBaseIsoGroupReadback (((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b))
    (W.schemePairRightBase D a b) (W.schemePairLeftBase D b a)
    (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage) (W.schemeSwapStage_left D a b)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativePairGroupReadback"
def schemeNativePairGroupReadback (a b : P) :
    Readback ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)) ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)) (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage).hom (W.schemeNativePairIso D a b).hom :=
  (W.schemeCanonicalPairGroupReadback D a b).compId (W.schemeNativePairBaseGroupReadback D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
