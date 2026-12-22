import RequestProject.Reuse.WittFrobeniusReducedMap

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

/-- The original (p-h)-annihilated cokernel reduces to an hbar-annihilated cokernel.
The sign is removed by additive closure of the actual image. -/
theorem wittFrobeniusReducedMap_cokernel (h : W) :
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  ∀ φ : M →ₗ[W] Tw,
    (∀ z : Tw, @SMul.smul W Tw (ringHomTensorTargetModule W W σ M).toSMul
      ((p : W) - h) z ∈ LinearMap.range φ) →
    ∀ z : powerSeriesFrobeniusTensor d p k Cbar,
      @SMul.smul K _ (powerSeriesFrobeniusTensorTargetModule d p k Cbar).toSMul (ρ h) z ∈
        LinearMap.range (wittFrobeniusReducedMap d p k M φ) := by
  letI := ringHomTensorAddCommGroup W W σ M
  letI := ringHomTensorTargetModule W W σ M
  letI := ringHomTensorAddCommGroup W K ρ M
  letI := ringHomTensorTargetModule W K ρ M
  letI := ringHomTensorAddCommGroup W K ρ Tw
  letI := ringHomTensorTargetModule W K ρ Tw
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k Cbar
  letI := powerSeriesFrobeniusTensorTargetModule d p k Cbar
  intro φ hφ z
  have hsurj := (wittFrobeniusTensorComparison d p k M).surjective z
  obtain ⟨v, rfl⟩ := hsurj
  letI : Algebra W K := (ρ).toAlgebra
  have hb := scalarExtension_cokernel_annihilator W K M Tw ((p : W) - h) φ hφ v
  change ρ ((p : W) - h) • v ∈ LinearMap.range (ringHomTensorMap W K ρ M Tw φ) at hb
  obtain ⟨c, hc⟩ := hb
  have hneg : (-ρ h) • (wittFrobeniusTensorComparison d p k M v) ∈
      LinearMap.range (wittFrobeniusReducedMap d p k M φ) := by
    refine ⟨c, ?_⟩
    change wittFrobeniusTensorComparison d p k M (ringHomTensorMap W K ρ M Tw φ c) = _
    rw [hc, map_smul, wittPowerSeriesReduction_E]
  simpa only [neg_smul, neg_neg] using!
    (LinearMap.range (wittFrobeniusReducedMap d p k M φ)).neg_mem hneg
end VasiuICM
#print axioms VasiuICM.wittFrobeniusReducedMap_cokernel
