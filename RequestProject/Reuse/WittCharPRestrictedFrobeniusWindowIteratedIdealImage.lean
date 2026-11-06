import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowIteration
import RequestProject.Reuse.RingHomTensorMapIdealImage
import RequestProject.Reuse.WittCharPRestrictedPTorsionZeroHead
import RequestProject.Reuse.ProjectiveIdealImageTorsionKilling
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
theorem wittCharPRestrictedFrobeniusWindowFunctorIterate_map_range_ideal (hf : LinearMap.range f.toLinearMap ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y)) (j : ℕ) :
    LinearMap.range ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map f).toLinearMap ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj Y)) := by
  have hstable : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ≤ Ideal.comap (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) := by
    intro a ha
    change (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) ((wittCharPRestrictedFrobenius p A k ρ hρ n hn) a) = 0
    rw [wittCharPRestrictedDividedFrobenius_relation p A k ρ hρ n hn ⟨a, ha⟩]
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  induction j with
  | zero => exact hf
  | succ j ih =>
      letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X)
      letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X)
      letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj Y)
      letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj Y)
      exact ringHomTensorMap_range_le_ideal (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj Y) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) hstable ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map f).toLinearMap ih

theorem wittCharPRestrictedFrobeniusWindowFunctorIterate_map_kills_p_torsion (hf : LinearMap.range f.toLinearMap ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y)) (j : ℕ) (x : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X))
    (hx : (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • x = 0) : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map f).toLinearMap x = 0 := by
  exact projectiveIdealImage_kills_scalar_torsion (wittCharPRestrictedSubring p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj Y) (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    (fun a ha i hi => wittCharPRestricted_pTorsion_mul_zeroHead p A k ρ hρ n hn a i ha hi)
    ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map f).toLinearMap (wittCharPRestrictedFrobeniusWindowFunctorIterate_map_range_ideal p A k ρ hρ n hn X Y f hf j) x hx

theorem wittCharPRestrictedFrobeniusWindowFunctorIterate_map_mem_hodge (hf : LinearMap.range f.toLinearMap ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y)) (j : ℕ) (x : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X)) :
    ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map f).toLinearMap x ∈ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj Y).hodge := by
  exact ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj Y).ideal_hodge ((wittCharPRestrictedFrobeniusWindowFunctorIterate_map_range_ideal p A k ρ hρ n hn X Y f hf j) (LinearMap.mem_range_self ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map f).toLinearMap x))
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_map_range_ideal
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_map_range_ideal
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_map_kills_p_torsion
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_map_kills_p_torsion
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_map_mem_hodge
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowFunctorIterate_map_mem_hodge
