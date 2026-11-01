import RequestProject.Vasiu.ActualFiniteSchemePairLeftGroupReadback
import RequestProject.Vasiu.ActualFiniteSchemePairRightGroupReadback
import RequestProject.Vasiu.ActualFiniteSchemePairPatchReadback
import RequestProject.Vasiu.ActualFiniteSchemePairLeftEpi
import RequestProject.Reuse.CartesianGroupPairMapEpi

/-! Operation reflection for the SAME already-produced canonical pair iso.
Only literal double-base-change group structures are used. -/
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


theorem schemeCanonicalPairIso_literal_one (a b : P) :
    ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).one ≫ (W.schemeCanonicalPairIso D a b).hom = ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairRightBase D a b)).one := by
  have hb := actualLocalizedCanonicalProjection_fpqc R i (s a*s b) D.stage
  letI : Flat (W.schemePairFullMap D a b) := hb.1
  letI : Surjective (W.schemePairFullMap D a b) := hb.2.1
  letI : Epi (W.schemePairFullMap D a b) := Flat.epi_of_flat_of_surjective _
  exact TwoPatchGroupReflection.map_one (W.schemePatchPairLeftGroupReadback D a b) (W.schemePatchPairRightGroupReadback D a b) (W.schemeCanonicalPairIso D a b).hom (W.schemeCanonicalPairIso_patch_readback D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeCanonicalPairIso_literal_one
