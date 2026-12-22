import RequestProject.Vasiu.ActualFiniteSchemePairLeftGroupReadback
import RequestProject.Vasiu.ActualFiniteSchemePairRightGroupReadback
import RequestProject.Vasiu.ActualFiniteSchemePairPatchReadback
import RequestProject.Vasiu.ActualFiniteSchemePairLeftEpi
import RequestProject.Reuse.CartesianGroupPairMapEpi
import RequestProject.Vasiu.ActualFiniteSchemeCanonicalPairGroupOver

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


theorem schemeCanonicalPairIso_literal_mul (a b : P) :
    ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).mul ≫ (W.schemeCanonicalPairIso D a b).hom =
      pullback.map ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairRightBase D a b)).hom ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairRightBase D a b)).hom
        (W.schemeCanonicalPairIso D a b).hom (W.schemeCanonicalPairIso D a b).hom (𝟙 _)
        (by simpa using! (W.schemeCanonicalPairIso_literal_over D a b).symm)
        (by simpa using! (W.schemeCanonicalPairIso_literal_over D a b).symm) ≫ ((((M b).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D b)).baseChange (W.schemePairRightBase D a b)).mul := by
  letI : Epi (W.schemePatchPairLeftOriginalMap D a b) := W.schemePatchPairLeftOriginalMap_epi D a b
  have hb := actualLocalizedCanonicalProjection_fpqc R i (s a*s b) D.stage
  letI : Flat (W.schemePairFullMap D a b) := hb.1
  letI : Surjective (W.schemePairFullMap D a b) := hb.2.1
  let rL := W.schemePatchPairLeftGroupReadback D a b
  let rH := W.schemePatchPairRightGroupReadback D a b
  letI : Epi (pullback.map (A.baseChange (uPair a b)).hom (A.baseChange (uPair a b)).hom
      ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom
      (W.schemePatchPairLeftOriginalMap D a b) (W.schemePatchPairLeftOriginalMap D a b)
      (W.schemePairFullMap D a b) rL.over.symm rL.over.symm) :=
    cartesianPairMap_epi (W.schemePatchPairLeftOriginalMap D a b)
      (A.baseChange (uPair a b)).hom ((((M a).model.toCommGroupSchemeOver).baseChange (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b)).hom (W.schemePairFullMap D a b)
      (W.schemePatchPairLeftOriginalMap_cartesian D a b)
  exact TwoPatchGroupReflection.map_mul rL rH (W.schemeCanonicalPairIso D a b).hom (W.schemeCanonicalPairIso_patch_readback D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeCanonicalPairIso_literal_mul
