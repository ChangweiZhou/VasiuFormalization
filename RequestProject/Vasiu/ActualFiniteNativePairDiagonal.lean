import RequestProject.Vasiu.ActualFiniteSchemeNativePairData
import RequestProject.Vasiu.ActualFiniteSchemeDiagonalNormalization
import RequestProject.Vasiu.ActualLocalizedDiagonalSwap
import RequestProject.Reuse.LiteralDiagonalComparisonIdentity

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
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeNativePairIso_self_hom"

theorem schemeNativePairIso_self_hom (a : P) :
    (W.schemeNativePairIso D a a).hom = 𝟙 _ := by
  change (W.schemeCanonicalPairIso D a a).hom ≫
    (W.schemeNativePairBaseIso D a a).hom = _
  exact literalDiagonalComparison_identity
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D a a) (W.schemePairRightBase D a a)
    (W.schemeDiagonalStageLeg_eq D a)
    (actualLocalizedStageSwapSpecIso R i (s a) (s a) D.stage)
    (actualLocalizedStageSwapSpec_self R i (s a) D.stage)
    (W.schemeSwapStage_left D a a)
    (W.schemeCanonicalPairIso D a a) (W.schemeCanonicalDiagonalIso_eq D a)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
