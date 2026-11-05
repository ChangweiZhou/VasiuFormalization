import RequestProject.Reuse.WittRestrictedCoefficientIdealLinear
import RequestProject.Reuse.NilpotentSplitTestKernelNilpotent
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

/-- Native scalar compatibility of the genuine kernel unitization inclusion. -/
theorem wittUnitizationKernel_scalar_square :
    (WittVector.map (p := p) κ).comp α = β := by
  apply RingHom.ext
  intro r
  apply WittVector.ext
  intro i
  change κ (sectionMap A K0 ((s r).coeff i)) = sectionMap A N ((s r).coeff i)
  exact congrArg (fun h : A →+* Unitization A N => h ((s r).coeff i))
    (map_section A K0 N (NonUnitalSubalgebraClass.subtype K0))

/-- The genuine kernel augmentation ideal identifies linearly with the actual relative Witt kernel. -/
def wittUnitizationKernelLinearEquiv (d : ℕ)
    (hd : (RingHom.ker (augmentation A N))^d = ⊥) :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A K0) J) α;
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) K) β;
    wittRestrictedIdeal p (Unitization A K0) J ≃ₗ[R]
      wittRestrictedIdeal p (Unitization A N) K := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A K0) J) α
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) K) β
  exact wittRestrictedCoefficientIdealLinearEquiv p R (Unitization A K0) (Unitization A N)
    κ J K (le_of_eq (kernelMap_augmentation_ideal A N N' φ)) α β
    (wittUnitizationKernel_scalar_square p R A N N' φ s)
    (kernelMap_injective A N N' φ) (kernelMap_augmentation_lift A N N' φ)
    d (map_kernel_pow_eq_bot A N N' φ d hd)

/-- The comparison preserves the actual underlying Witt map. -/
theorem wittUnitizationKernelLinearEquiv_coe (d : ℕ)
    (hd : (RingHom.ker (augmentation A N))^d = ⊥)
    (z : wittRestrictedIdeal p (Unitization A K0) J) :
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A K0) J) α;
    letI := Module.compHom (wittRestrictedIdeal p (Unitization A N) K) β;
    (wittUnitizationKernelLinearEquiv p R A N N' φ s d hd z : WittVector p (Unitization A N)) =
      WittVector.map κ z := by
  rfl
end VasiuICM
