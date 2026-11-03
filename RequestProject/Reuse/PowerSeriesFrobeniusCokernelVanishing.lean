import RequestProject.Reuse.PowerSeriesFrobeniusVanishing

noncomputable section
namespace VasiuICM
variable (d p : ℕ) (hp : 0 < p) (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
variable (M : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin d) k) M]
local notation "S" => MvPowerSeries (Fin d) k
local notation "N" => powerSeriesFrobeniusTensor d p k M

include hp in
/-- The checked strict-order result with its hypothesis stated on the literal cokernel quotient. -/
theorem powerSeriesFrobenius_cokernel_vanishing
    (a h : S) (ha : a ≠ 0) (hkill : ∀ c : M, a • c = 0)
    (he : h.order < ((p - 1 : ℕ) : ℕ∞)) :
    letI := powerSeriesFrobeniusTensorAddCommGroup d p k M
    letI := powerSeriesFrobeniusTensorTargetModule d p k M
    ∀ φ : M →ₗ[S] N,
      (∀ z : N ⧸ LinearMap.range φ, h • z = 0) → Subsingleton M := by
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k M
  letI := powerSeriesFrobeniusTensorTargetModule d p k M
  intro φ hcoker
  apply powerSeriesFrobenius_order_vanishing d p hp k M a h ha hkill he φ
  intro z
  apply (Submodule.Quotient.mk_eq_zero (LinearMap.range φ)).mp
  exact hcoker (Submodule.Quotient.mk z)
end VasiuICM
#print axioms VasiuICM.powerSeriesFrobenius_cokernel_vanishing
