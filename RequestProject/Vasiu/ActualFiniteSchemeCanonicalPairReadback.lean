import RequestProject.Vasiu.ActualFiniteSchemeCanonicalPairGroupOne
import RequestProject.Vasiu.ActualFiniteSchemeCanonicalPairGroupInv
import RequestProject.Vasiu.ActualFiniteSchemeCanonicalPairGroupMul
import RequestProject.Reuse.LiteralBaseIsoGroupReadback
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





run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeCanonicalPairGroupReadback"
def schemeCanonicalPairGroupReadback (a b : P) :
    Readback ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)) ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairRightBase D a b)) (𝟙 _) (W.schemeCanonicalPairIso D a b).hom := {
  «over» := (W.schemeCanonicalPairIso_literal_over D a b).trans (Category.comp_id _).symm
  one := by simpa only [Category.id_comp] using! (W.schemeCanonicalPairIso_literal_one D a b).symm
  inv := (W.schemeCanonicalPairIso_literal_inv D a b).symm
  mul := (W.schemeCanonicalPairIso_literal_mul D a b).symm }

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
