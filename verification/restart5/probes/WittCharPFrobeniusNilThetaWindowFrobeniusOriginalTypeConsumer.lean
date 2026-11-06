import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowFrobenius
noncomputable section
namespace VasiuICM
open CategoryTheory TensorProduct
universe uA uK uT uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
theorem consume_component (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (N : AugmentationNilAlgebra.{uA,uT} A) :
  ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).obj X) ((wittCharPRestrictedFrobeniusWindowNatTrans.{uA,uK,uP} p A k ρ hρ n hn).app X)).app N =
    ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p).app N) ≫ ((wittCharPFrobeniusNilThetaWindowNaturalIso.{uA,uK,uT,uP} p A k ρ hρ n hn).hom.app X).app N := by
  have h := wittCharPFrobeniusNilThetaWindow_frobenius_app.{uA,uK,uT,uP} p A k ρ hρ n hn X N
  exact h
example (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (N : AugmentationNilAlgebra.{uA,uT} A) :
  (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn).obj X) ((wittCharPRestrictedFrobeniusWindowNatTrans.{uA,uK,uP} p A k ρ hρ n hn).app X)).app N).hom =
    ((((wittCharPFrobeniusNilThetaWindowNaturalIso.{uA,uK,uT,uP} p A k ρ hρ n hn).hom.app X).app N).hom).comp ((((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p).app N)).hom) := by
  exact congrArg AddCommGrpCat.Hom.hom (wittCharPFrobeniusNilThetaWindow_frobenius_app.{uA,uK,uT,uP} p A k ρ hρ n hn X N)
end VasiuICM
