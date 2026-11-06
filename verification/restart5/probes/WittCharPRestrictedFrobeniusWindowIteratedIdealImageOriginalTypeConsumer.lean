import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowIteratedIdealImage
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
  (X Y : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
variable (f : X ⟶ Y)
def consume_wittCharPRestrictedFrobeniusWindowFunctorIterate_map_range_ideal (hf : LinearMap.range f.toLinearMap ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y)) (j : ℕ) :
    LinearMap.range ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map f).toLinearMap ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj Y)) := wittCharPRestrictedFrobeniusWindowFunctorIterate_map_range_ideal p A k ρ hρ n hn X Y f hf j

def consume_wittCharPRestrictedFrobeniusWindowFunctorIterate_map_kills_p_torsion (hf : LinearMap.range f.toLinearMap ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y)) (j : ℕ) (x : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X))
    (hx : (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • x = 0) : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map f).toLinearMap x = 0 := wittCharPRestrictedFrobeniusWindowFunctorIterate_map_kills_p_torsion p A k ρ hρ n hn X Y f hf j x hx

def consume_wittCharPRestrictedFrobeniusWindowFunctorIterate_map_mem_hodge (hf : LinearMap.range f.toLinearMap ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y)) (j : ℕ) (x : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X)) :
    ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map f).toLinearMap x ∈ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj Y).hodge := wittCharPRestrictedFrobeniusWindowFunctorIterate_map_mem_hodge p A k ρ hρ n hn X Y f hf j x
end VasiuICM
