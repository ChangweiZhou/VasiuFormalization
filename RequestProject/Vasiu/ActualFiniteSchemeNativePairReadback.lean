import RequestProject.Vasiu.ActualFiniteSchemeNativePairBaseReadback

/-! Literal native pair transition and its original-source certificates. -/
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




theorem schemeNativePairIso_readback (a b : P) :
    W.schemePatchPairLeftOriginalMap D a b ≫ (W.schemeNativePairIso D a b).hom =
      W.schemeSwapOriginalMap a b ≫ W.schemePatchPairLeftOriginalMap D b a := by
  change W.schemePatchPairLeftOriginalMap D a b ≫
    (W.schemeCanonicalPairIso D a b).hom ≫ (W.schemeNativePairBaseIso D a b).hom = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (W.schemeNativePairBaseIso D a b).hom)
      (W.schemeCanonicalPairIso_patch_readback D a b)).trans
        (W.schemeNativePairBaseIso_readback D a b))

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePairIso_readback
