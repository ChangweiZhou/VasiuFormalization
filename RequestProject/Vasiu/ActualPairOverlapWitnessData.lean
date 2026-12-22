import RequestProject.Vasiu.ActualPairRefinementOriginalMaps
import RequestProject.Reuse.GroupOverlapCertificate
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {s₀ s₁ : actualStageRing R i} {U : Scheme} {A : AbelianSchemeCore U}
  {u₀ : Spec (.of (actualLocalizedFullRing R i s₀)) ⟶ U}
  {u₁ : Spec (.of (actualLocalizedFullRing R i s₁)) ⟶ U}
  {u : Spec (.of (actualLocalizedFullRing R i (s₀*s₁))) ⟶ U}
  (h₀ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u)
  (h₁ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u)
  (M₀ : ActualLocalizedAbelianModel R i s₀ (A.baseChange u₀))
  (M₁ : ActualLocalizedAbelianModel R i s₁ (A.baseChange u₁))


structure ActualPairOverlapWitness where
  refinement : ActualPairRefinement (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
    (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁
  certificate : GroupOverlapCertificate refinement.leftModel.toCommGroupSchemeOver
    refinement.rightModel.toCommGroupSchemeOver
    (refinement.leftOriginalMap (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) (M₀ := M₀) (M₁ := M₁) h₀)
    (refinement.rightOriginalMap (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) (M₀ := M₀) (M₁ := M₁) h₁)

namespace ActualPairOverlapWitness
variable {h₀ h₁ M₀ M₁} (W : ActualPairOverlapWitness
  (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
  (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) h₀ h₁ M₀ M₁)

def iso : W.refinement.leftModel.carrier ≅ W.refinement.rightModel.carrier := W.certificate.iso

theorem hom_readback :
    W.refinement.leftOriginalMap (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) (M₀ := M₀) (M₁ := M₁) h₀ ≫ W.iso.hom =
    W.refinement.rightOriginalMap (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) (M₀ := M₀) (M₁ := M₁) h₁ := W.certificate.hom_readback

theorem inv_readback :
    W.refinement.rightOriginalMap (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) (M₀ := M₀) (M₁ := M₁) h₁ ≫ W.iso.inv =
    W.refinement.leftOriginalMap (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) (M₀ := M₀) (M₁ := M₁) h₀ := W.certificate.inv_readback

theorem «over» : W.iso.hom ≫ W.refinement.rightModel.hom = W.refinement.leftModel.hom :=
  W.certificate.over

theorem one : W.refinement.leftModel.one ≫ W.iso.hom = W.refinement.rightModel.one := W.certificate.one

theorem inv : W.refinement.leftModel.inv ≫ W.iso.hom = W.iso.hom ≫ W.refinement.rightModel.inv := W.certificate.inv

theorem mul : W.refinement.leftModel.mul ≫ W.iso.hom =
    pullback.map W.refinement.leftModel.hom W.refinement.leftModel.hom
      W.refinement.rightModel.hom W.refinement.rightModel.hom W.iso.hom W.iso.hom (𝟙 _)
      (by simpa using! W.over.symm) (by simpa using! W.over.symm) ≫ W.refinement.rightModel.mul :=
  W.certificate.mul
end ActualPairOverlapWitness
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualPairOverlapWitness.hom_readback
#print axioms VasiuICM.ActualStageAtlas.ActualPairOverlapWitness.mul
