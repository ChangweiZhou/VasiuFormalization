import RequestProject.Vasiu.StandardModularActualSourceFiniteProduction

/-! Live actual modular finite production. Corrected public declarations
remain in `VasiuICM.StandardModularActualProduction`, with finite geometry
and genuinely supplied all-level EP data. Exact historical source is
preserved as verification text provenance; its old API is intentionally
not exported. The 32 reviewed historical callers require separately checked
migration. No uncompiled legacy module is imported or claimed available,
and no compatibility alias restores the old finite-EP route. -/

#print axioms VasiuICM.StandardModularActualProduction.ActualModularProductionInput.transferData
#print axioms VasiuICM.StandardModularActualProduction.ActualModularProductionInput.ofSourceFaithful
