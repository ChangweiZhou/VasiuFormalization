import RequestProject.Reuse.CategoricalIteratedThetaIso
import RequestProject.Reuse.WittCharPFrobeniusNilThetaWindowNaturalIso
import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowIteration
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uK uT uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def wittCharPFrobeniusNilThetaIterateIso (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  ((dependentEndofunctorIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) j) ⋙ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X) ≅ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X) := dependentThetaIterateIso (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (AugmentationNilAlgebra.{uA,uT} A) (AddCommGrpCat.{max uA uT uP}) (wittCharPRestrictedFrobeniusWindowFunctor.{uA,uK,uP} p A k ρ hρ n hn) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn) (wittCharPFrobeniusNilThetaWindowNaturalIso.{uA,uK,uT,uP} p A k ρ hρ n hn) j X

theorem wittCharPFrobeniusNilThetaIterateIso_zero (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn 0 X) = Functor.leftUnitor ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X) := rfl

theorem wittCharPFrobeniusNilThetaIterateIso_succ (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn (j+1) X) = (Functor.isoWhiskerRight (dependentEndofunctorIterateLeftSuccIso (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) j) ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X)) ≪≫
    (Functor.associator (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (dependentEndofunctorIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) j) ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X)) ≪≫
      (Functor.isoWhiskerLeft (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X)) ≪≫
        ((wittCharPFrobeniusNilThetaWindowNaturalIso.{uA,uK,uT,uP} p A k ρ hρ n hn).app ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) := rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFrobeniusNilThetaIterateIso
#print axioms VasiuICM.wittCharPFrobeniusNilThetaIterateIso
#check @VasiuICM.wittCharPFrobeniusNilThetaIterateIso_zero
#print axioms VasiuICM.wittCharPFrobeniusNilThetaIterateIso_zero
#check @VasiuICM.wittCharPFrobeniusNilThetaIterateIso_succ
#print axioms VasiuICM.wittCharPFrobeniusNilThetaIterateIso_succ
