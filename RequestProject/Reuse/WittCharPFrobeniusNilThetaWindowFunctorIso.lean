import RequestProject.Reuse.WittCharPFrobeniusNilThetaFunctorIso
import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctor
import RequestProject.Reuse.WittCharPFrobeniusNilThetaChosenWindowCokernelEquiv
noncomputable section
namespace VasiuICM
open CategoryTheory TensorProduct
universe uA uK uT uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def wittCharPFrobeniusNilThetaWindowFunctorIso (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  ((VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) ⋙ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X) ≅ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj ((wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).obj X) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X.hodge
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X.hodge
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X.hodge X X.hodge.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X))) le_sup_right
  exact wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uT,max uA uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective

theorem wittCharPFrobeniusNilThetaWindowFunctorIso_hom_app (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (T : AugmentationNilAlgebra.{uA,uT} A) :
  ((wittCharPFrobeniusNilThetaWindowFunctorIso.{uA,uK,uT,uP} p A k ρ hρ n hn X).hom.app T).hom = (wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv.{uA,uK,uT,uP} p A k ρ hρ n hn T X).toAddMonoidHom := rfl

theorem wittCharPFrobeniusNilThetaWindowFunctorIso_inv_app (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (T : AugmentationNilAlgebra.{uA,uT} A) :
  ((wittCharPFrobeniusNilThetaWindowFunctorIso.{uA,uK,uT,uP} p A k ρ hρ n hn X).inv.app T).hom = (wittCharPFrobeniusNilThetaChosenWindowCokernelEquiv.{uA,uK,uT,uP} p A k ρ hρ n hn T X).symm.toAddMonoidHom := rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaWindowFunctorIso
#print axioms VasiuICM.wittCharPFrobeniusNilThetaWindowFunctorIso
#check @VasiuICM.wittCharPFrobeniusNilThetaWindowFunctorIso_hom_app
#print axioms VasiuICM.wittCharPFrobeniusNilThetaWindowFunctorIso_hom_app
#check @VasiuICM.wittCharPFrobeniusNilThetaWindowFunctorIso_inv_app
#print axioms VasiuICM.wittCharPFrobeniusNilThetaWindowFunctorIso_inv_app
