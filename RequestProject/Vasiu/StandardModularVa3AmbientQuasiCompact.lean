import RequestProject.Vasiu.StandardModularActualProduction

/-! Actual finite-base quasi-compactness at the target reflex prime.
The finite base model and its existing quasi-compactness field are retained.
No statement about a Mumford-descended component or an infinite-level smooth
model is exported here. The historical source is preserved as text provenance;
its two descended-component endpoints require separately checked source data.
-/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.StandardModularActualProduction.ActualModularProductionInput
open CategoryTheory AlgebraicGeometry Limits
variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]
variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

omit [Fact p.Prime] in
/-- Quasi-compactness of the actual finite base model survives its native
base change to the target reflex prime. -/
theorem quasiCompact_baseModelOverTargetPrime
    (hbase : QuasiCompact M.baseModel.structureMorphism) :
    QuasiCompact M.transferData.baseModelOverTargetPrime.structureMorphism := by
  letI : QuasiCompact M.transferData.baseModel.structureMorphism := hbase
  change QuasiCompact (Limits.pullback.snd M.transferData.baseModel.structureMorphism
    (Spec.map (CommRingCat.ofHom M.transferData.localizationHom)))
  infer_instance

omit [Fact p.Prime] in
/-- The corrected production input already supplies finite-base
quasi-compactness; no additional geometry premise is required. -/
theorem quasiCompact_baseModelOverTargetPrime_of_production :
    QuasiCompact M.transferData.baseModelOverTargetPrime.structureMorphism :=
  M.quasiCompact_baseModelOverTargetPrime M.baseModel_quasiCompact

#print axioms quasiCompact_baseModelOverTargetPrime
#print axioms quasiCompact_baseModelOverTargetPrime_of_production
end VasiuICM.StandardModularActualProduction.ActualModularProductionInput
