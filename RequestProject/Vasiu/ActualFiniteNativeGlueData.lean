import Mathlib.AlgebraicGeometry.Gluing
import RequestProject.Vasiu.ActualFiniteNativeTripleFac
import RequestProject.Vasiu.ActualFiniteNativeTripleCocycle
import RequestProject.Vasiu.ActualFiniteNativeOverlapOpen
import RequestProject.Vasiu.ActualFiniteNativeOverlapDiagonal
import RequestProject.Vasiu.ActualFiniteNativePairDiagonal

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



def schemeNativeGlueData : Scheme.GlueData where
  J := P
  U := W.schemeNativePatch D
  V := fun ab => W.schemeNativeOverlap D ab.1 ab.2
  f := W.schemeNativeOverlapInclusion D
  f_mono := W.schemeNativeOverlapInclusion_mono D
  f_id := W.schemeNativeOverlapInclusion_self_isIso D
  t := fun a b => (W.schemeNativePairIso D a b).hom
  t_id := W.schemeNativePairIso_self_hom D
  t' := W.schemeNativeTripleMap D
  t_fac := W.schemeNativeTripleMap_fac D
  cocycle := W.schemeNativeTripleMap_cocycle D
  f_open := W.schemeNativeOverlapInclusion_open D

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
