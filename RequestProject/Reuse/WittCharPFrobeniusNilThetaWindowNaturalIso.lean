import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowFunctorIso
import RequestProject.Reuse.WittCharPFrobeniusNilThetaChosenWindowNaturality
import Mathlib.CategoryTheory.Whiskering
noncomputable section
namespace VasiuICM
open CategoryTheory TensorProduct
universe uA uK uT uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def wittCharPFrobeniusNilThetaWindowNaturalIso : ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn) ⋙ (Functor.whiskeringLeft (AugmentationNilAlgebra.{uA,uT} A) (AugmentationNilAlgebra.{uA,uT} A) (AddCommGrpCat.{max uA uT uP})).obj (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p)) ≅ ((wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn) ⋙ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn)) :=
  NatIso.ofComponents (fun X => wittCharPFrobeniusNilThetaWindowFunctorIso.{uA,uK,uT,uP} p A k ρ hρ n hn X) (by
    intro X Y f
    apply NatTrans.ext
    funext T
    apply AddCommGrpCat.ext
    intro z
    have h := wittCharPFrobeniusNilThetaChosenCokernelEquiv_window_natural.{uA,uK,uT,uP} p A k ρ hρ n hn T X Y f
    exact DFunLike.congr_fun h z)

theorem wittCharPFrobeniusNilThetaWindowNaturalIso_hom_app (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPFrobeniusNilThetaWindowNaturalIso.{uA,uK,uT,uP} p A k ρ hρ n hn).hom.app X = (wittCharPFrobeniusNilThetaWindowFunctorIso.{uA,uK,uT,uP} p A k ρ hρ n hn X).hom := rfl

theorem wittCharPFrobeniusNilThetaWindowNaturalIso_inv_app (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPFrobeniusNilThetaWindowNaturalIso.{uA,uK,uT,uP} p A k ρ hρ n hn).inv.app X = (wittCharPFrobeniusNilThetaWindowFunctorIso.{uA,uK,uT,uP} p A k ρ hρ n hn X).inv := rfl
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaWindowNaturalIso
#print axioms VasiuICM.wittCharPFrobeniusNilThetaWindowNaturalIso
#check @VasiuICM.wittCharPFrobeniusNilThetaWindowNaturalIso_hom_app
#print axioms VasiuICM.wittCharPFrobeniusNilThetaWindowNaturalIso_hom_app
#check @VasiuICM.wittCharPFrobeniusNilThetaWindowNaturalIso_inv_app
#print axioms VasiuICM.wittCharPFrobeniusNilThetaWindowNaturalIso_inv_app
