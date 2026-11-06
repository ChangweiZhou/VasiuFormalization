import RequestProject.Reuse.WittCharPFrobeniusNilThetaIteration
import RequestProject.Reuse.CategoricalIteratedThetaTransport
import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowFrobenius
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uK uT uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
theorem wittCharPFrobeniusNilThetaIterate_frobenius_app (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (N : (AugmentationNilAlgebra.{uA,uT} A)) :
  ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := (wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X) ((wittCharPRestrictedFrobeniusWindowNatTransIterate.{uA,uK,uP} p A k ρ hρ n hn j).app X)).app N =
    ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((dependentNatTransIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p) j).app N) ≫ (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).hom.app N := by
  exact dependentThetaIterateIso_transport (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (AugmentationNilAlgebra.{uA,uT} A) (AddCommGrpCat.{max uA uT uP}) (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn) (wittCharPFrobeniusNilThetaWindowNaturalIso.{uA,uK,uT,uP} p A k ρ hρ n hn) (wittCharPRestrictedFrobeniusWindowNatTrans.{uA,uK,uP} p A k ρ hρ n hn) (VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p)
    (fun X N => wittCharPFrobeniusNilThetaWindow_frobenius_app.{uA,uK,uT,uP} p A k ρ hρ n hn X N) j X N

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaIterate_frobenius_app
#print axioms VasiuICM.wittCharPFrobeniusNilThetaIterate_frobenius_app
