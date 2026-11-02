import RequestProject.Vasiu.ActualFiniteNativeTripleData
import RequestProject.Vasiu.ActualLocalizedNativeOverlapGeometry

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





/- Official exact-name premise-suggestion metadata exclusion; theorem unchanged. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativeOverlapInclusion_open"

theorem schemeNativeOverlapInclusion_open (a b : P) :
    IsOpenImmersion (W.schemeNativeOverlapInclusion D a b) := by
  letI : IsOpenImmersion (W.schemePairLeftBase D a b) :=
    actualLocalizedStageProductLeft_open R i (s a) (s b) D.stage
  change IsOpenImmersion (pullback.fst
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D a b))
  infer_instance

/- Official exact-name premise-suggestion metadata exclusion; theorem unchanged. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativeOverlapInclusion_mono"

theorem schemeNativeOverlapInclusion_mono (a b : P) :
    Mono (W.schemeNativeOverlapInclusion D a b) := by
  letI := W.schemeNativeOverlapInclusion_open D a b
  infer_instance

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
