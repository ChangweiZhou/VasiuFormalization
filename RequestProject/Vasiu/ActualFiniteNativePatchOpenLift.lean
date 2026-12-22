import RequestProject.Vasiu.ActualFiniteNativePatchGround
import Mathlib.AlgebraicGeometry.OpenImmersion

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






variable (V : (Spec (.of (actualStageRing R D.stage.right))).Opens)
  (hV : ∀ a, Set.range (W.schemeNativePatchGround D a) ⊆ (V : Set _))

def schemeNativePatchOpenLift (a : P) : W.schemeNativePatch D a ⟶ V :=
  IsOpenImmersion.lift V.ι (W.schemeNativePatchGround D a)
    (by simpa only [Scheme.Opens.range_ι] using! hV a)

theorem schemeNativePatchOpenLift_fac (a : P) :
    W.schemeNativePatchOpenLift D V hV a ≫ V.ι = W.schemeNativePatchGround D a :=
  IsOpenImmersion.lift_fac _ _ _

theorem schemeNativePatchOpenLift_compat (a b : P) :
    W.schemeNativeOverlapInclusion D a b ≫ W.schemeNativePatchOpenLift D V hV a =
      ((W.schemeNativePairIso D a b).hom ≫ W.schemeNativeOverlapInclusion D b a) ≫
        W.schemeNativePatchOpenLift D V hV b := by
  apply (cancel_mono V.ι).mp
  simp only [Category.assoc, schemeNativePatchOpenLift_fac]
  exact W.schemeNativePatchGround_compat D a b

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePatchOpenLift_fac
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePatchOpenLift_compat
