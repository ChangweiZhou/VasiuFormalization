import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowMap
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def wittCharPRestrictedFrobeniusWindowFunctor : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) := by
  exact {
    obj := wittCharPRestrictedFrobeniusWindow p A k ρ hρ n hn
    map := fun a => wittCharPRestrictedFrobeniusWindowMap p A k ρ hρ n hn _ _ a
    map_id := wittCharPRestrictedFrobeniusWindowMap_id p A k ρ hρ n hn
    map_comp := fun a b => wittCharPRestrictedFrobeniusWindowMap_comp p A k ρ hρ n hn _ _ _ a b }

theorem wittCharPRestrictedFrobeniusWindowFunctor_obj (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).obj X = (wittCharPRestrictedFrobeniusWindow p A k ρ hρ n hn X) := by
  rfl

theorem wittCharPRestrictedFrobeniusWindowFunctor_map (X Y : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (a : X ⟶ Y) :
  (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map a = (wittCharPRestrictedFrobeniusWindowMap p A k ρ hρ n hn X Y a) := by
  rfl
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowFunctor
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowFunctor
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowFunctor_obj
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowFunctor_obj
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowFunctor_map
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowFunctor_map
