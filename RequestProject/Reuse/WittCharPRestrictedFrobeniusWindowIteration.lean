import RequestProject.Reuse.CategoricalDependentIteration
import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowNatTrans
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def wittCharPRestrictedFrobeniusWindowFunctorIterate (j : ℕ) :
  (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) := by
  exact (dependentEndofunctorIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) j)

theorem wittCharPRestrictedFrobeniusWindowFunctorIterate_zero :
  (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn 0) = 𝟭 (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) := by
  rfl

theorem wittCharPRestrictedFrobeniusWindowFunctorIterate_succ (j : ℕ) :
  (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn (j+1)) = (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j) ⋙ (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) := by
  rfl

def wittCharPRestrictedFrobeniusWindowNatTransIterate (j : ℕ) :
  𝟭 (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⟶ (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j) := by
  exact (dependentNatTransIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn) j)

theorem wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_app (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn 0).app X = 𝟙 X := by
  rfl

theorem wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn (j+1)).app X = (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X ≫ (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X)) := by
  rfl

theorem wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app_alt (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn (j+1)).app X = (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn X) ≫ (wittCharPRestrictedFrobeniusWindowMap p A k ρ hρ n hn X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X)) := by
  exact dependentNatTransIterate_succ_app_alt (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn) j X

theorem wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_linear (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn 0).app X).toLinearMap = LinearMap.id := by
  rfl

theorem wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn (j+1)).app X).toLinearMap = (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X)).toLinearMap.comp ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X).toLinearMap := by
  rfl

theorem wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear_alt (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn (j+1)).app X).toLinearMap = (wittCharPRestrictedFrobeniusWindowMap p A k ρ hρ n hn X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X)).toLinearMap.comp (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn X).toLinearMap := by
  exact congrArg (fun a => a.toLinearMap) (wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app_alt p A k ρ hρ n hn j X)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_zero
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_zero
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_succ
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_succ
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_app
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_app
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app_alt
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app_alt
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_linear
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_linear
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear_alt
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear_alt
