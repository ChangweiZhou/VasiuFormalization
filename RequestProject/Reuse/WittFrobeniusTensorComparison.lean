import RequestProject.Reuse.WittPowerSeriesFrobeniusReduction
import RequestProject.Reuse.RingHomScalarExtensionData
import RequestProject.Reuse.RingHomScalarExtensionSquare
import RequestProject.Reuse.PowerSeriesFrobeniusTensorAction

noncomputable section
namespace VasiuICM
variable (d p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => MvPowerSeries (Fin d) (WittVector p k)
local notation "K" => MvPowerSeries (Fin d) k
local notation "ρ" => wittPowerSeriesReduction d p k
local notation "σ" => wittPowerSeriesFrobenius d p k

theorem wittPowerSeriesFrobenius_square :
    letI := powerSeries_expChar d p k
    (ρ).comp σ = (frobenius K p).comp ρ := by
  letI := powerSeries_expChar d p k
  apply RingHom.ext
  intro a
  exact wittPowerSeriesReduction_frobenius d p k a

variable (M : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin d) (WittVector p k)) M]
local notation "Cbar" => ringHomTensorCarrier W K ρ M
local notation "Tw" => ringHomTensorCarrier W W σ M

/-- The actual Witt/Frobenius tensor comparison, with the same target action as M1286. -/
def wittFrobeniusTensorComparison :
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  ringHomTensorCarrier W K ρ Tw ≃ₗ[K] powerSeriesFrobeniusTensor d p k Cbar := by
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  letI := powerSeries_expChar d p k
  exact ringHomScalarExtensionSquare W W K K σ ρ ρ (frobenius K p)
    (wittPowerSeriesFrobenius_square d p k) M
end VasiuICM
#print axioms VasiuICM.wittPowerSeriesFrobenius_square
#print axioms VasiuICM.wittFrobeniusTensorComparison
