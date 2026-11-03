import RequestProject.Reuse.WittSeriesStrictOrderVanishing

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

/-- Source-form strict Witt-series vanishing, with uniform torsion and annihilator witnesses produced from existential hypotheses. -/
theorem wittSeriesStrictOrder_vanishing_source
    (h : W) (hpower : ∃ n : ℕ, ∀ m : M, (p : W) ^ n • m = 0)
    (hann : ∃ f : W, f ∉ Ideal.span {(p : W)} ∧ ∀ m : M, f • m = 0)
    (he : (ρ h).order ≤ ((p - 2 : ℕ) : ℕ∞)) :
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
  obtain ⟨n, hn⟩ := hpower
  obtain ⟨f, hf, hfm⟩ := hann
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt : p - 2 < p - 1 := by omega
  have he' : (ρ h).order < ((p - 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt he (ENat.coe_lt_coe.mpr hlt)
  exact wittSeriesStrictOrder_vanishing d p k M n f h hn hf hfm he' φ hcoker
end VasiuICM
#print axioms VasiuICM.wittSeriesStrictOrder_vanishing_source
