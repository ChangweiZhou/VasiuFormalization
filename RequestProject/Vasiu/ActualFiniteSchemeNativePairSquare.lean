import RequestProject.Vasiu.ActualFiniteSchemeNativePairOperations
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





def schemeNativePairSquareMap (a b : P) :
    pullback ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom ⟶ pullback ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)).hom ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairLeftBase D b a)).hom :=
  pullback.map _ _ _ _ (W.schemeNativePairIso D a b).hom (W.schemeNativePairIso D a b).hom (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage).hom
    (W.schemeNativePairGroupReadback D a b).over.symm (W.schemeNativePairGroupReadback D a b).over.symm

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativePairSquareMap_fst"
theorem schemeNativePairSquareMap_fst (a b : P) :
    W.schemeNativePairSquareMap D a b ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (W.schemeNativePairIso D a b).hom := by
  simp only [schemeNativePairSquareMap, pullback.map, pullback.lift_fst]

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativePairSquareMap_snd"
theorem schemeNativePairSquareMap_snd (a b : P) :
    W.schemeNativePairSquareMap D a b ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (W.schemeNativePairIso D a b).hom := by
  simp only [schemeNativePairSquareMap, pullback.map, pullback.lift_snd]
end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
