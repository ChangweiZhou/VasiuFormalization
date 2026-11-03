import RequestProject.Reuse.WittSeriesStrictOrderVanishing
import RequestProject.Reuse.WittNormalizedRamification

noncomputable section
namespace VasiuICM
variable (d p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (M : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin d) (WittVector p k)) M]
local notation "W" => MvPowerSeries (Fin d) (WittVector p k)
local notation "K" => MvPowerSeries (Fin d) k
local notation "ρ" => wittPowerSeriesReduction d p k
local notation "σ" => wittPowerSeriesFrobenius d p k
local notation "Cbar" => ringHomTensorCarrier W K ρ M
local notation "Tw" => ringHomTensorCarrier W W σ M

/-- Conditional literal normalized quotient form: the order bound is produced from ramification nonmembership, not assumed. -/
theorem wittNormalizedQuotient_vanishing
    (n : ℕ) (f h : W) (hpower : ∀ m : M, (p : W) ^ n • m = 0)
    (hf : f ∉ Ideal.span {(p : W)}) (hkill : ∀ m : M, f • m = 0)
    (hzero : MvPowerSeries.constantCoeff h = 0)
    (m : Ideal (W ⧸ Ideal.span {(p : W) - h}))
    (hX : ∀ i, Ideal.Quotient.mk (Ideal.span {(p : W) - h}) (MvPowerSeries.X i) ∈ m)
    (hp : (p : W ⧸ Ideal.span {(p : W) - h}) ∉ m ^ (p - 1)) :
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  ∀ φ : M →ₗ[W] Tw,
    (∀ z : Tw ⧸ LinearMap.range φ, ((p : W) - h) • z = 0) → Subsingleton M := by
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  intro φ hcoker
  exact wittSeriesStrictOrder_vanishing d p k M n f h hpower hf hkill
    (wittNormalizedQuotient_reducedOrder_lt d p k h hzero m hX (p - 1) hp)
    φ hcoker
end VasiuICM
#print axioms VasiuICM.wittNormalizedQuotient_vanishing
