import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3RepresentedFamilyComulRange
import RequestProject.Concrete.FamilyChartOverlapCompatibleNonVacuity

/-!
# Focused gate for the patching route to the comultiplication range condition

This gate pins the P2 advance of this round: the range condition of `n`-chart
tensor descent is obtained from `n`-chart Milnor patching in the base-change
presentation, and no longer only from an ambient comultiplication.

It checks that

* the base-change presentation of `n`-chart patching exists and its existence
  half really goes through `FamilyModulePatching`;
* the range condition is *characterized* by overlap-compatible chart
  liftability, both in the abstract cross-base form and for the `n`-chart
  coordinate equalizer;
* the represented `n`-chart descended affine group can be built from overlap
  compatibility, and that route does **not** use the ambient comultiplication
  route;
* the criterion is non-vacuous.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedFamilyComulRange

private def fbc : Name := `VasiuICM.FamilyBaseChangePatching
private def fce : Name := `VasiuICM.FamilyChartEqualizer
private def cbd : Name := `VasiuICM.CrossBaseTensorDescent
private def diag : Name :=
  `VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram
private def taut : Name := `VasiuICM.TautologicalChartDiagram

run_cmd liftTermElabM do
  let env ← getEnv
  for needed in
      [fbc ++ `overlapLeft,
       fbc ++ `overlapRight,
       fbc ++ `quotTensorEquivQuotSMul_overlapLeft,
       fbc ++ `quotTensorEquivQuotSMul_overlapRight,
       fbc ++ `compatible_of_overlap_eq,
       fbc ++ `exists_tmul_of_compatible,
       fbc ++ `exists_unique_tmul_of_compatible,
       `VasiuICM.TensorTargetDescent.comultiplicationInRange_of_patching,
       cbd ++ `comultiplicationInRange_of_patching,
       cbd ++ `comultiplicationInRange_of_comparisonEquiv,
       cbd ++ `comultiplicationInRange_iff_exists_compatible_lift,
       fce ++ `comulInRange_of_patching,
       fce ++ `comulEffectivity_of_patching,
       fce ++ `nativeTensorEquiv,
       fce ++ `chartComulLift,
       fce ++ `ComulOverlapCompatible,
       fce ++ `comulInRange_of_overlapCompatible,
       fce ++ `comulEffectivity_of_overlapCompatible,
       fce ++ `comulOverlapCompatible_of_comulInRange,
       fce ++ `comulInRange_iff_overlapCompatible,
       fce ++ `comulOverlapCompatible_of_overlapComparison,
       fce ++ `comulEffectivity_of_overlapComparison,
       diag ++ `chartComparison_bijective_of_ambient,
       diag ++ `comulInRange_of_overlapCompatible,
       diag ++ `familyDescendedAffineGroupOfOverlapCompatible,
       diag ++ `familyDescendedAffineGroupOfOverlapCompatibleOfComaximal,
       taut ++ `taut_chartComparison_bijective,
       taut ++ `taut_comulOverlapCompatible,
       taut ++ `taut_comulEffectivity_of_overlapCompatible,
       taut ++ `intComulOverlapCompatible] do
    unless env.contains needed do
      throwError "focused comultiplication-range regression: `{needed}` is missing"

/-! The base-change patching theorem must be the module patching theorem, not a
re-proof. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (fbc ++ `exists_tmul_of_compatible)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused comultiplication-range regression: patching opaque"
  let used := constsOf val
  unless used.contains
      `VasiuICM.FamilyModulePatching.fromBase_surjective_of_distributive do
    throwError "focused comultiplication-range regression: base-change patching no \
      longer goes through `n`-chart module patching"
  unless used.contains `Module.Flat.smul_top_distributive do
    throwError "focused comultiplication-range regression: the distributivity law is \
      no longer transported to the module"

/-! The range condition must be derived from patching, not from an ambient
comultiplication. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (cbd ++ `comultiplicationInRange_of_patching)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused comultiplication-range regression: range theorem opaque"
  let used := constsOf val
  unless used.contains (fbc ++ `exists_tmul_of_compatible) do
    throwError "focused comultiplication-range regression: the range condition is \
      no longer obtained from base-change patching"
  if used.contains (fce ++ `comulInRange_of_ambientComul) then
    throwError "focused comultiplication-range regression: the range condition \
      silently reuses the ambient comultiplication route"

/-! The represented `n`-chart affine group of this round must go through the
overlap-compatibility range theorem and not through an ambient
comultiplication. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (diag ++ `familyDescendedAffineGroupOfOverlapCompatible)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused comultiplication-range regression: construction opaque"
  let used := constsOf val
  unless used.contains (diag ++ `comulInRange_of_overlapCompatible) do
    throwError "focused comultiplication-range regression: the descended affine group \
      no longer goes through the overlap-compatibility range theorem"
  if used.contains (diag ++ `comulInRange_of_ambientComul) ||
      used.contains (diag ++ `familyDescendedAffineGroupOfAmbientComul) then
    throwError "focused comultiplication-range regression: the descended affine group \
      silently reuses the ambient comultiplication route"

/-! Non-vacuity must be a genuine instance of the criterion. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (taut ++ `taut_comulOverlapCompatible)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused comultiplication-range regression: non-vacuity opaque"
  let used := constsOf val
  unless used.contains (fce ++ `comulOverlapCompatible_of_comulInRange) do
    throwError "focused comultiplication-range regression: the non-vacuity witness no \
      longer instantiates the criterion"

end Moonenv.FocusedFamilyComulRange

#print axioms VasiuICM.FamilyBaseChangePatching.exists_tmul_of_compatible
#print axioms VasiuICM.FamilyBaseChangePatching.exists_unique_tmul_of_compatible
#print axioms VasiuICM.CrossBaseTensorDescent.comultiplicationInRange_of_patching
#print axioms
  VasiuICM.CrossBaseTensorDescent.comultiplicationInRange_iff_exists_compatible_lift
#print axioms VasiuICM.FamilyChartEqualizer.comulInRange_iff_overlapCompatible
#print axioms VasiuICM.FamilyChartEqualizer.comulEffectivity_of_overlapComparison
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.familyDescendedAffineGroupOfOverlapCompatible
#print axioms VasiuICM.TautologicalChartDiagram.intComulOverlapCompatible
