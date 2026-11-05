import RequestProject.Reuse.WittUnitizationKernelLinearEquiv
import Mathlib.LinearAlgebra.TensorProduct.Map
noncomputable section
namespace VasiuICM
open VasiuNilpotentSplitTest
universe uR uA uN uN'
variable (p : ℕ) [Fact p.Prime] (R : Type uR) [CommRing R]
  (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (N' : Type uN') [NonUnitalCommRing N'] [Module A N']
  [IsScalarTower A N' N'] [SMulCommClass A N' N']
  (φ : N →ₙₐ[A] N') (s : R →+* WittVector p A)
local notation "K0" => kernelAlgebra A N N' φ
local notation "κ" => kernelMap A N N' φ
local notation "J" => RingHom.ker (augmentation A K0)
local notation "K" => RingHom.ker (VasiuNilpotentSplitTest.map A N N' φ)
local notation "α" => (RingHom.comp (WittVector.map (p := p) (sectionMap A K0)) s)
local notation "β" => (RingHom.comp (WittVector.map (p := p) (sectionMap A N)) s)

variable (P : Type*) [AddCommGroup P] [Module R P]
open TensorProduct
/-- The actual relative coefficient comparison tensors with any base module. -/
def wittUnitizationKernelTensorEquiv (d : ℕ)
    (hd : (RingHom.ker (augmentation A N))^d = ⊥) :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A K0) J) α;
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) K) β;
    (wittRestrictedIdeal p (Unitization A K0) J) ⊗[R] P ≃ₗ[R]
      (wittRestrictedIdeal p (Unitization A N) K) ⊗[R] P := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A K0) J) α
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) K) β
  exact (wittUnitizationKernelLinearEquiv p R A N N' φ s d hd).rTensor P

/-- Its pure tensor readback is the literal genuine kernel Witt map. -/
theorem wittUnitizationKernelTensorEquiv_tmul (d : ℕ)
    (hd : (RingHom.ker (augmentation A N))^d = ⊥)
    (z : wittRestrictedIdeal p (Unitization A K0) J) (x : P) :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A K0) J) α;
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) K) β;
    wittUnitizationKernelTensorEquiv p R A N N' φ s P d hd (z ⊗ₜ[R] x) =
      (wittRestrictedCoefficientIdealMap p (Unitization A K0) (Unitization A N) κ J K
        (le_of_eq (kernelMap_augmentation_ideal A N N' φ)) z) ⊗ₜ[R] x := by
  rfl
end VasiuICM
