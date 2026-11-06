import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowFunctor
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
def consume_wittCharPRestrictedFrobeniusWindowFunctor : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) := wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn

def consume_wittCharPRestrictedFrobeniusWindowFunctor_obj (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X = (wittCharPRestrictedFrobeniusWindow p A k ρ hρ n hn X) := wittCharPRestrictedFrobeniusWindowFunctor_obj p A k ρ hρ n hn X

def consume_wittCharPRestrictedFrobeniusWindowFunctor_map (X Y : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (a : X ⟶ Y) :
  (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map a = (wittCharPRestrictedFrobeniusWindowMap p A k ρ hρ n hn X Y a) := wittCharPRestrictedFrobeniusWindowFunctor_map p A k ρ hρ n hn X Y a

def reconstruct_wittCharPRestrictedFrobeniusWindowFunctor : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) := by
  exact {
    obj := wittCharPRestrictedFrobeniusWindow p A k ρ hρ n hn
    map := fun a => wittCharPRestrictedFrobeniusWindowMap p A k ρ hρ n hn _ _ a
    map_id := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map_id
    map_comp := fun a b => (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map_comp a b }

theorem consume_functor_id (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) : (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map (𝟙 X) = 𝟙 ((wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X) :=
  (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map_id X

theorem consume_functor_comp (X Y Z : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (a : X ⟶ Y) (b : Y ⟶ Z) :
  (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map (a ≫ b) = (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map a ≫ (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map b := (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map_comp a b
end VasiuICM
