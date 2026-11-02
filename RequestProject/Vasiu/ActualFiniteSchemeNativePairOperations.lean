import RequestProject.Vasiu.ActualFiniteSchemeNativePairGroupReadback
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





run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativePairIso_literal_over"
theorem schemeNativePairIso_literal_over (a b : P) :
    (W.schemeNativePairIso D a b).hom ≫ ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)).hom = ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom ≫ (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage).hom :=
  (W.schemeNativePairGroupReadback D a b).over

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativePairIso_literal_one"
theorem schemeNativePairIso_literal_one (a b : P) :
    ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).one ≫ (W.schemeNativePairIso D a b).hom = (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage).hom ≫ ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)).one :=
  (W.schemeNativePairGroupReadback D a b).one.symm

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativePairIso_literal_inv"
theorem schemeNativePairIso_literal_inv (a b : P) :
    ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).inv ≫ (W.schemeNativePairIso D a b).hom = (W.schemeNativePairIso D a b).hom ≫ ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)).inv :=
  (W.schemeNativePairGroupReadback D a b).inv.symm

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativePairIso_literal_mul"
theorem schemeNativePairIso_literal_mul (a b : P) :
    ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).mul ≫ (W.schemeNativePairIso D a b).hom =
      pullback.map ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)).hom ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)).hom
        (W.schemeNativePairIso D a b).hom (W.schemeNativePairIso D a b).hom (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage).hom
        (W.schemeNativePairGroupReadback D a b).over.symm (W.schemeNativePairGroupReadback D a b).over.symm ≫ ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)).mul :=
  (W.schemeNativePairGroupReadback D a b).mul.symm
end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
