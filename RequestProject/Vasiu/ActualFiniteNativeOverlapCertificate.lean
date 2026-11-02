import RequestProject.Vasiu.ActualFiniteNativeGlueData
import RequestProject.Reuse.GenericTypedGlueInterface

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



/- Official exact-name automatic suggestion metadata exclusion only. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativeOverlap_isPullback"

theorem schemeNativeOverlap_isPullback (a b : P) :
    IsPullback (W.schemeNativeOverlapInclusion D a b)
      ((W.schemeNativePairIso D a b).hom ≫ W.schemeNativeOverlapInclusion D b a)
      ((W.schemeNativeGlueData D).ι a) ((W.schemeNativeGlueData D).ι b) :=
  TypedNativeGlue.nativeOverlap_isPullback (W.schemeNativeGlueData D) a b

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
