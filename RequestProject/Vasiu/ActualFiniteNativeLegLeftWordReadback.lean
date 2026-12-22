import RequestProject.Reuse.TwoArrowReadback
import RequestProject.Vasiu.ActualFiniteSchemeTripleCycleReadback
import RequestProject.Vasiu.ActualFiniteSchemeTripleToPair13Readback

-- The timing harness at the end of this file requires synchronous elaboration; `lake build`
-- elaborates asynchronously by default, so make the file synchronous explicitly.
set_option Elab.async false

run_elab do
  let out ← IO.getStdout
  out.putStrLn "SYNC_NORMAL_START"
  out.flush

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



/- Metadata policy: exclude only this declaration-name component from automatic
premise-suggestion indexing. Its theorem type/proof and all exported extensions remain intact. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeTripleCycle_pair13_word_readback"

/-- Literal left native-leg word, using only the two named readbacks. -/
theorem schemeTripleCycle_pair13_word_readback (a b c : P) :
    W.schemeTripleFirstOriginalMap D a b c ≫
      ((W.schemeTripleCycleIso D a b c).hom ≫ W.schemeTripleFirstToPair13 D b c a) =
    (ActualTripleSource.cycleOriginalMap R i P s A uP uPair hleft hright a b c ≫
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair b c a) (uPair b a)
        (ActualTripleSource.fullPair13 R i P s b c a)
        (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft b c a)) ≫ W.schemePatchPairLeftOriginalMap D b a :=
  twoArrowReadback
    (W.schemeTripleFirstOriginalMap D a b c)
    (W.schemeTripleFirstOriginalMap D b c a)
    (W.schemePatchPairLeftOriginalMap D b a)
    (W.schemeTripleCycleIso D a b c).hom
    (W.schemeTripleFirstToPair13 D b c a)
    (ActualTripleSource.cycleOriginalMap R i P s A uP uPair hleft hright a b c)
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair b c a) (uPair b a)
        (ActualTripleSource.fullPair13 R i P s b c a)
        (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft b c a))
    (W.schemeTripleCycleIso_readback D a b c)
    (W.schemeTripleFirstToPair13_readback D b c a)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas

run_elab do
  let emit := fun (s : String) => do
    let out ← IO.getStdout
    out.putStrLn s
    out.flush
  let opts ← Lean.getOptions
  unless !Lean.Elab.async.get opts && !Lean.debug.skipKernelTC.get opts do
    throwError "Expected synchronous checked pipeline"
  let env ← Lean.getEnv
  let checked := env.checked.get
  match checked.find? `VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleCycle_pair13_word_readback with
  | some (.thmInfo _) => pure ()
  | _ => throwError "Checked theorem missing"
  emit "SYNC_NORMAL_CHECKED_THM_DONE"
  let t ← IO.monoMsNow
  emit "SYNC_NORMAL_AXIOMS_BEGIN"
  let axs ← Lean.collectAxioms `VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleCycle_pair13_word_readback
  for ax in axs do
    unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
      throwError "Nonstandard axiom"
  let t' ← IO.monoMsNow
  emit s!"SYNC_NORMAL_AXIOMS_DONE names={axs.toList} elapsed_ms={t'-t}"
