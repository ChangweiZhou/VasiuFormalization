import RequestProject.Vasiu.ActualFiniteNativeTripleData
import RequestProject.Vasiu.ActualFiniteSchemeTripleCycleThree

/-! Exact native triple-pullback interface, without construction of GlueData. -/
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
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativeTripleMap_cocycle"

theorem schemeNativeTripleMap_cocycle (a b c : P) :
    W.schemeNativeTripleMap D a b c ≫ W.schemeNativeTripleMap D b c a ≫
      W.schemeNativeTripleMap D c a b = 𝟙 _ :=
  glueTriplePullbackMap_cocycle
    (W.schemeNativePatch D) (W.schemeNativeOverlap D)
    (W.schemeNativeOverlapInclusion D) (W.schemeNativeTripleModel D)
    (W.schemeTripleFirstToPair12 D) (W.schemeTripleFirstToPair13 D)
    (W.schemeTripleFirst_intersection_isPullback D) (W.schemeTripleCycleIso D)
    (W.schemeTripleCycleIso_three D) a b c

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
