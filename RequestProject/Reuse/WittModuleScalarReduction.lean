import RequestProject.Reuse.WittPowerSeriesReduction
import RequestProject.Reuse.RingHomScalarExtensionData
import RequestProject.Reuse.PrincipalReductionScalarExtension

noncomputable section
namespace VasiuICM
variable (d p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
variable (M : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin d) (WittVector p k)) M]
local notation "W" => MvPowerSeries (Fin d) (WittVector p k)
local notation "K" => MvPowerSeries (Fin d) k
local notation "ρ" => wittPowerSeriesReduction d p k
local notation "Cbar" => ringHomTensorCarrier W K ρ M

/-- Exact literal quotient/scalar-extension equivalence for the original Witt-series module. -/
def wittModuleScalarReductionEquiv :=
  letI : Algebra W K := (ρ).toAlgebra
  principalReductionScalarExtension W K (p : W)
    (wittPowerSeriesReduction_surjective d p k) (wittPowerSeriesReduction_ker d p k) M

def wittModuleScalarReductionEquiv_mk (m : M) :=
  letI : Algebra W K := (ρ).toAlgebra
  principalReductionScalarExtension_mk W K (p : W)
    (wittPowerSeriesReduction_surjective d p k) (wittPowerSeriesReduction_ker d p k) M m

theorem wittModuleScalarReduction_subsingleton (h : Subsingleton Cbar) :
    Subsingleton (QuotSMulTop (p : W) M) := by
  letI : Algebra W K := (ρ).toAlgebra
  exact principalReductionScalarExtension_subsingleton W K (p : W)
    (wittPowerSeriesReduction_surjective d p k) (wittPowerSeriesReduction_ker d p k) M h

theorem wittModuleScalarReduction_annihilator (a : W) (h : ∀ m : M, a • m = 0) :
    letI := ringHomTensorAddCommGroup W K ρ M
    letI := ringHomTensorTargetModule W K ρ M
    ∀ z : Cbar, @SMul.smul K Cbar (ringHomTensorTargetModule W K ρ M).toSMul (ρ a) z = 0 := by
  letI : Algebra W K := (ρ).toAlgebra
  exact scalarExtension_annihilator W K M a h
end VasiuICM
#print axioms VasiuICM.wittModuleScalarReductionEquiv
#print axioms VasiuICM.wittModuleScalarReductionEquiv_mk
#print axioms VasiuICM.wittModuleScalarReduction_subsingleton
#print axioms VasiuICM.wittModuleScalarReduction_annihilator
