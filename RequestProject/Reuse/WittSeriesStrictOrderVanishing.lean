import RequestProject.Reuse.WittFrobeniusReducedCokernel
import RequestProject.Reuse.PowerSeriesFrobeniusVanishing
import RequestProject.Reuse.UniformPowerTorsionReduction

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

/-- The strict Witt-series vanishing statement underlying Vasiu-Zink Lemma 11(a).
The cokernel is literal; no finite-generation, injectivity, or mixed-characteristic flatness premise. -/
theorem wittSeriesStrictOrder_vanishing
    (n : ℕ) (f h : W) (hpower : ∀ m : M, (p : W) ^ n • m = 0)
    (hf : f ∉ Ideal.span {(p : W)}) (hkill : ∀ m : M, f • m = 0)
    (he : (ρ h).order < ((p - 1 : ℕ) : ℕ∞)) :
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
  have himage : ∀ z : Tw, ((p : W) - h) • z ∈ LinearMap.range φ := by
    intro z
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range φ)).mp
      (hcoker (Submodule.Quotient.mk z))
  have hred : Subsingleton Cbar :=
    powerSeriesFrobenius_order_vanishing d p (Fact.out : p.Prime).pos k Cbar
      (ρ f) (ρ h) ((wittPowerSeriesReduction_ne_zero_iff d p k f).mpr hf)
      (wittModuleScalarReduction_annihilator d p k M f hkill) he
      (wittFrobeniusReducedMap d p k M φ)
      (wittFrobeniusReducedMap_cokernel d p k M h φ himage)
  exact uniformPowerTorsion_subsingleton_of_quotSMulTop W M (p : W) n hpower
    (wittModuleScalarReduction_subsingleton d p k M hred)
end VasiuICM
#print axioms VasiuICM.wittSeriesStrictOrder_vanishing
