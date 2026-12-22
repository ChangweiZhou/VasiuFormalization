import RequestProject.Vasiu.OriginalMarkedFamilySwap
import RequestProject.Vasiu.OriginalMarkedIsoclassBaseChange
import RequestProject.Vasiu.UniversalNativeMarkedFamily

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal marking-swap commutes with the existing geometric pullback.
The universal inverse object is that same pullback of the native family. -/
noncomputable section
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree
variable {T U : Type} [CommRing T] [CommRing U]

theorem baseChange_swap (A : OriginalMarkedFamily T) (phi : T →+* U) :
    A.swap.baseChange phi = (A.baseChange phi).swap := rfl

variable (R : Type) [CommRing R] [Algebra R T] [Algebra R U]

theorem isoclassSwap_map (phi : T →ₐ[R] U) (q : Isoclass T) :
    isoclassSwap (isoclassMap R phi q) = isoclassMap R phi (isoclassSwap q) := by
  refine Quotient.inductionOn q ?_
  intro A
  change (A.baseChange phi.toRingHom).swap.toIsoclass =
    (A.swap.baseChange phi.toRingHom).toIsoclass
  rw [baseChange_swap]

theorem universalNativeFamily_baseChange (phi : CoordinateRing R →ₐ[R] T) :
    (universalNativeFamily R).baseChange phi.toRingHom = universalPullbackFamily R phi := rfl

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.baseChange_swap
#print axioms VasiuICM.OriginalMarkedFamily.isoclassSwap_map
#print axioms VasiuICM.OriginalMarkedFamily.universalNativeFamily_baseChange
