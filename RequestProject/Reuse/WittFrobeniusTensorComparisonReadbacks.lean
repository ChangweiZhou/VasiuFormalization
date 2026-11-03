import RequestProject.Reuse.WittFrobeniusTensorComparison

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

theorem wittFrobeniusTensorComparison_tmul (b : K) (s : W) (m : M) :
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  wittFrobeniusTensorComparison d p k M
      (ringHomTensorTmul W K ρ Tw b (ringHomTensorTmul W W σ M s m)) =
    powerSeriesFrobeniusTmul d p k Cbar (ρ s * b) (ringHomTensorTmul W K ρ M 1 m) := by
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  letI := powerSeries_expChar d p k
  exact ringHomScalarExtensionSquare_tmul W W K K σ ρ ρ (frobenius K p)
    (wittPowerSeriesFrobenius_square d p k) M b s m

theorem wittFrobeniusTensorComparison_symm_tmul (b a : K) (m : M) :
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  (wittFrobeniusTensorComparison d p k M).symm
      (powerSeriesFrobeniusTmul d p k Cbar b (ringHomTensorTmul W K ρ M a m)) =
    ringHomTensorTmul W K ρ Tw (a ^ p * b) (ringHomTensorTmul W W σ M 1 m) := by
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  letI := powerSeries_expChar d p k
  exact ringHomScalarExtensionSquare_symm_tmul W W K K σ ρ ρ (frobenius K p)
    (wittPowerSeriesFrobenius_square d p k) M b a m

theorem wittFrobeniusTensorComparison_smul (a : K) :
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  ∀ z : ringHomTensorCarrier W K ρ Tw,
    wittFrobeniusTensorComparison d p k M
      (@SMul.smul K _ (ringHomTensorTargetModule W K ρ Tw).toSMul a z) =
    @SMul.smul K _ (powerSeriesFrobeniusTensorTargetModule d p k Cbar).toSMul a
      (wittFrobeniusTensorComparison d p k M z) := by
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  intro z
  exact map_smul (wittFrobeniusTensorComparison d p k M) a z
end VasiuICM
#print axioms VasiuICM.wittFrobeniusTensorComparison_tmul
#print axioms VasiuICM.wittFrobeniusTensorComparison_symm_tmul
#print axioms VasiuICM.wittFrobeniusTensorComparison_smul
