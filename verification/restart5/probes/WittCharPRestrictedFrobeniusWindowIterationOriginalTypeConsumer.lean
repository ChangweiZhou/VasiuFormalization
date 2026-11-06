import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowIteration
set_option pp.universes true
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def consume_wittCharPRestrictedFrobeniusWindowFunctorIterate (j : ℕ) :
  (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) := wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j

def consume_wittCharPRestrictedFrobeniusWindowFunctorIterate_zero :
  (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn 0) = 𝟭 (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) := wittCharPRestrictedFrobeniusWindowFunctorIterate_zero p A k ρ hρ n hn

def consume_wittCharPRestrictedFrobeniusWindowFunctorIterate_succ (j : ℕ) :
  (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn (j+1)) = (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j) ⋙ (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) := wittCharPRestrictedFrobeniusWindowFunctorIterate_succ p A k ρ hρ n hn j

def consume_wittCharPRestrictedFrobeniusWindowNatTransIterate (j : ℕ) :
  𝟭 (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⟶ (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j) := wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j

def consume_wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_app (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn 0).app X = 𝟙 X := wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_app p A k ρ hρ n hn X

def consume_wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn (j+1)).app X = (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X ≫ (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X)) := wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app p A k ρ hρ n hn j X

def consume_wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app_alt (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn (j+1)).app X = (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn X) ≫ (wittCharPRestrictedFrobeniusWindowMap p A k ρ hρ n hn X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X)) := wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_app_alt p A k ρ hρ n hn j X

def consume_wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_linear (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn 0).app X).toLinearMap = LinearMap.id := wittCharPRestrictedFrobeniusWindowNatTransIterate_zero_linear p A k ρ hρ n hn X

def consume_wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn (j+1)).app X).toLinearMap = (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X)).toLinearMap.comp ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X).toLinearMap := wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear p A k ρ hρ n hn j X

def consume_wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear_alt (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn (j+1)).app X).toLinearMap = (wittCharPRestrictedFrobeniusWindowMap p A k ρ hρ n hn X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X)).toLinearMap.comp (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn X).toLinearMap := wittCharPRestrictedFrobeniusWindowNatTransIterate_succ_linear_alt p A k ρ hρ n hn j X

theorem consume_iteration_functor_body (j : ℕ) : (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j) = (dependentEndofunctorIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) j) := by
  rfl

theorem consume_iteration_nattrans_body (j : ℕ) : (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j) = (dependentNatTransIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn) j) := by
  rfl

def reconstruct_iteration_functor (j : ℕ) : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) := {
  obj := (dependentEndofunctorIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) j).obj
  map := fun a => (dependentEndofunctorIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) j).map a
  map_id := (dependentEndofunctorIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) j).map_id
  map_comp := fun a b => (dependentEndofunctorIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) j).map_comp a b }

theorem consume_iteration_obj (j : ℕ) (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X = (dependentEndofunctorIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) j).obj X := by rfl

theorem consume_iteration_map (j : ℕ) (X Y : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (a : X ⟶ Y) :
  (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map a = (dependentEndofunctorIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) j).map a := by rfl

def reconstruct_iteration_nattrans (j : ℕ) : 𝟭 (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⟶ (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j) := {
  app := fun X => (dependentNatTransIterate (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn) j).app X
  naturality := (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).naturality }

theorem consume_iteration_naturality (j : ℕ) (X Y : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (a : X ⟶ Y) :
  a ≫ (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app Y = (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X ≫ (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map a := (wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).naturality a
end VasiuICM
