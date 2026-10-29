import RequestProject.Vasiu.StandardModularFiniteTransferData

/-! Actual M1 finite-transfer entry point. Its inputs are finite geometry and
separate genuine all-level EP covers; it does not manufacture identity covers. -/
noncomputable section
namespace VasiuICM.M1Production
noncomputable abbrev modularFiniteTransferData :=
  @ModularCurveLiteralSemantics.correctedPreabelianFiniteTransferData
#print axioms modularFiniteTransferData
end VasiuICM.M1Production
