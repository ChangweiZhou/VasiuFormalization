import RequestProject.Vasiu.ActualPairToPatchReadback
import RequestProject.Vasiu.ActualFiniteSchemeNativePairReadback
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
/-- Opaque associativity receiver; no actual atlas records are unfolded here. -/
theorem nativePairInclusion_of_readbacks
    {X0 X1 X2 X3 X4 X5 : Scheme}
    (qr : X0 ⟶ X1) (t : X1 ⟶ X2) (f : X2 ⟶ X3)
    (s : X0 ⟶ X4) (qrev : X4 ⟶ X2) (rleft : X4 ⟶ X5)
    (P : X5 ⟶ X3) (rright : X0 ⟶ X5)
    (ht : qr ≫ t = s ≫ qrev) (hf : qrev ≫ f = rleft ≫ P)
    (hr : s ≫ rleft = rright) : qr ≫ (t ≫ f) = rright ≫ P := by
  exact (Category.assoc qr t f).symm.trans
    ((congrArg (fun x => x ≫ f) ht).trans
      ((Category.assoc s qrev f).trans
        ((congrArg (fun x => s ≫ x) hf).trans
          ((Category.assoc s rleft P).symm.trans
            (congrArg (fun x => x ≫ P) hr)))))
end VasiuICM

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


theorem schemeNativePairOriginalMap_inclusion (a b : P) :
    W.schemePatchPairLeftOriginalMap D a b ≫
      ((W.schemeNativePairIso D a b).hom ≫ W.schemeNativeOverlapInclusion D b a) =
    SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP b)
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))))
      (hright a b) ≫ W.schemePatchOriginalMap D b := by
  have hc := originalRestriction_comp A.toCommGroupSchemeOver
    (uPair a b) (uPair b a) (uP b)
    (W.schemeSwapFullMap a b)
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s b) (s a))))
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))))
    (W.schemeSwap_source a b) (hleft b a) (hright a b) (W.schemeSwapFull_left a b)
  exact nativePairInclusion_of_readbacks
    (W.schemePatchPairLeftOriginalMap D a b)
    (W.schemeNativePairIso D a b).hom (W.schemeNativeOverlapInclusion D b a)
    (W.schemeSwapOriginalMap a b) (W.schemePatchPairLeftOriginalMap D b a)
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair b a) (uP b)
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s b) (s a))))
      (hleft b a))
    (W.schemePatchOriginalMap D b)
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP b)
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))))
      (hright a b))
    (W.schemeNativePairIso_readback D a b)
    (W.schemePatchPairLeftOriginalMap_inclusion D b a) hc

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePairOriginalMap_inclusion

#print axioms VasiuICM.nativePairInclusion_of_readbacks
