import RequestProject.Vasiu.StandardModularActualProduction

/-!
# Actual finite and full-cover geometry at the corrected production index

This replaces the historical index's finite-EP and identity-quotient assembly.
The retained `va3WiringInputs_hsurj` is now derived from finite smooth-model
geometry, not a finite integral-canonical-model predicate. Flatness and
surjectivity of the supplied genuine all-level covers are derived from their
actual pro-etale projections. No full-cover Smooth, equality of test classes,
selected-component SFF package, field N, K/Q comparison, identity compact
quotient, or full Va3/M1 witness is asserted here. Those old declarations are
not re-exported; the exact historical source is preserved as text provenance.
-/

namespace VasiuICM.StandardModularActualProduction
open AlgebraicGeometry

namespace ActualModularProductionInput
variable {p : ℕ} {hp : p.Prime} {five_le_p : 5 ≤ p}
variable (M : ActualModularProductionInput p hp five_le_p)

/-- The actual finite Hodge-cover model is surjective over the arithmetic base. -/
theorem va3WiringInputs_hsurj :
    Surjective M.transferData.coverModel.structureMorphism :=
  M.transferData.coverModel_isSmoothIntegralModel.surjective

/-- Flatness of the supplied full Hodge-cover source, without full smoothness. -/
theorem coverAllLevel_flat : Flat M.coverAllLevel.structureMorphism := by
  letI : Flat M.coverPresentation.model.structureMorphism := M.coverFiniteGeometry.flat
  exact M.coverAllLevel.flat

/-- Surjectivity of the supplied full Hodge-cover source. -/
theorem coverAllLevel_surjective : Surjective M.coverAllLevel.structureMorphism := by
  letI : Surjective M.coverPresentation.model.structureMorphism :=
    M.coverFiniteGeometry.surjective
  exact M.coverAllLevel.surjective

/-- Flatness of the supplied full adjoint source, without full smoothness. -/
theorem baseAllLevel_flat : Flat M.baseAllLevel.structureMorphism := by
  letI : Flat M.baseModel.structureMorphism := M.baseFiniteGeometry.flat
  exact M.baseAllLevel.flat

/-- Surjectivity of the supplied full adjoint source. -/
theorem baseAllLevel_surjective : Surjective M.baseAllLevel.structureMorphism := by
  letI : Surjective M.baseModel.structureMorphism := M.baseFiniteGeometry.surjective
  exact M.baseAllLevel.surjective

end ActualModularProductionInput
end VasiuICM.StandardModularActualProduction

#print axioms VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3WiringInputs_hsurj
#print axioms VasiuICM.StandardModularActualProduction.ActualModularProductionInput.coverAllLevel_flat
#print axioms VasiuICM.StandardModularActualProduction.ActualModularProductionInput.coverAllLevel_surjective
#print axioms VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseAllLevel_flat
#print axioms VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseAllLevel_surjective
