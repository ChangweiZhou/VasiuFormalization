import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3QuotientEqualizerFlatness
import RequestProject.Concrete.FlatSMulIntersectionSharpness

/-!
# Focused gate for the algebraic flatness route of the coordinate equalizer

This gate pins the P2 advance recorded in
`RequestProject/Conditional/AE3QuotientEqualizerFlatness.lean`: flatness of the
constructed two-chart coordinate equalizer over the global base is reduced to
the chart overlap, so the descended affine group can be built without any
geometric input away from `V(I_left + I_right)`.

It checks that

* the general two-ideal and `n`-chart flatness reductions exist;
* the descended affine group built from chart flatness really goes through the
  flatness reduction theorem, and not through the smoothness or projectivity
  criteria;
* the equalizer flatness characterization is derived from the general
  commutative-algebra theorem together with the represented Milnor comparison.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedAE3EqualizerFlatness

private def diag : Name :=
  `VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

run_cmd liftTermElabM do
  let env ← getEnv
  for needed in
      [`Module.Flat.of_quotient_flat_localizedModule,
       `Module.Flat.of_inf_eq_bot_localizedModule,
       `Module.Flat.of_inf_eq_bot_of_quotient_flat,
       `Module.Flat.of_iInf_eq_bot_of_quotient_flat,
       `Module.Flat.ideal_rTensor_injective_of_quotient_flat,
       `Module.flat_iff_quotient_flat_and_overlap,
       `Module.Flat.rTensor_quotientIdeal_subtype_injective,
       `Module.Flat.rTensor_subtype_injective_of_inf_of_quotient_flat,
       `Module.Flat.of_inf_eq_bot_of_chart_flat,
       `Module.Flat.of_finset_iInf_eq_bot_of_chart_flat,
       `Module.flat_iff_chart_flat,
       diag ++ `quotientBaseChange_flat_left,
       diag ++ `quotientBaseChange_flat_right,
       diag ++ `chartCoord_flat_of_flat,
       diag ++ `coordinateEqualizer_flat_localizedModule_of_chartFlat,
       diag ++ `coordinateEqualizer_flat_of_chartFlat_of_overlapFlat,
       diag ++ `coordinateEqualizer_flat_of_chartFlat_of_sup_eq_top,
       diag ++ `coordinateEqualizer_flat_iff,
       diag ++ `descendedAffineGroupOfChartFlat,
       diag ++ `coordinateEqualizer_flat_of_chartFlat,
       diag ++ `coordinateEqualizer_flat_iff_chartFlat,
       diag ++ `descendedAffineGroupOfChartFlatOnly,
       `VasiuICM.QuotientBaseGeometry.ComponentIdealFamily.flat_of_component_flat,
       `VasiuICM.FamilyIdealQuotientEqualizer.ker_fromBase,
       `VasiuICM.FamilyIdealQuotientEqualizer.fromBase_injective,
       `VasiuICM.FamilyIdealQuotientEqualizer.exists_representative_of_compatible,
       `VasiuICM.FamilyIdealQuotientEqualizer.baseEquivCompatible,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_exhaustive,
       `VasiuICM.QuotientBaseGeometry.ComponentIdealFamily.flat_of_component_flat_of_multiOverlapFlat,
       `VasiuICM.QuotientBaseGeometry.ComponentIdealFamily.baseEquivCompatibleFamily] do
    unless env.contains needed do
      throwError "focused equalizer-flatness regression: `{needed}` is missing"

/-! The purely algebraic affine group must be obtained from the flatness
reduction theorem, not from the smoothness or projectivity criteria. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (diag ++ `descendedAffineGroupOfChartFlat)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused equalizer-flatness regression: construction opaque"
  let used := constsOf val
  unless used.contains (diag ++ `coordinateEqualizer_flat_of_chartFlat_of_overlapFlat) do
    throwError "focused equalizer-flatness regression: the algebraic affine group \
      no longer goes through the flatness reduction theorem"
  if used.contains (diag ++ `descendedAffineGroupOfSmooth) ||
      used.contains (diag ++ `descendedAffineGroupOfProjective) then
    throwError "focused equalizer-flatness regression: the algebraic affine group \
      silently reuses a geometric flatness criterion"

/-! The chart flatness comparison must be the represented Milnor comparison,
and the reduction itself the general commutative-algebra theorem. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val :=
      (env.find? (diag ++ `coordinateEqualizer_flat_of_chartFlat_of_overlapFlat)).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused equalizer-flatness regression: reduction opaque"
  let used := constsOf val
  unless used.contains `Module.Flat.of_inf_eq_bot_of_quotient_flat do
    throwError "focused equalizer-flatness regression: the equalizer reduction is \
      no longer the general two-ideal flatness theorem"
  unless used.contains (diag ++ `quotientBaseChange_flat_left) &&
      used.contains (diag ++ `quotientBaseChange_flat_right) do
    throwError "focused equalizer-flatness regression: the chart inputs are no \
      longer the represented Milnor base-change comparisons"

/-! The unconditional (overlap-free) route must go through Milnor patching for
flat modules, and not through any geometric criterion. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (diag ++ `descendedAffineGroupOfChartFlatOnly)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused equalizer-flatness regression: construction opaque"
  let used := constsOf val
  unless used.contains (diag ++ `coordinateEqualizer_flat_of_chartFlat) do
    throwError "focused equalizer-flatness regression: the chart-flatness affine \
      group no longer goes through Milnor patching"
  if used.contains (diag ++ `descendedAffineGroupOfSmooth) ||
      used.contains (diag ++ `descendedAffineGroupOfProjective) then
    throwError "focused equalizer-flatness regression: the chart-flatness affine \
      group silently reuses a geometric flatness criterion"

run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (diag ++ `coordinateEqualizer_flat_of_chartFlat)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused equalizer-flatness regression: reduction opaque"
  let used := constsOf val
  unless used.contains `Module.Flat.of_inf_eq_bot_of_chart_flat do
    throwError "focused equalizer-flatness regression: the overlap-free equalizer \
      reduction is no longer Milnor patching for flat modules"

end Moonenv.FocusedAE3EqualizerFlatness

#print axioms Module.Flat.of_inf_eq_bot_of_quotient_flat
#print axioms Module.Flat.of_iInf_eq_bot_of_quotient_flat
#print axioms Module.Flat.ideal_rTensor_injective_of_quotient_flat
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.coordinateEqualizer_flat_iff
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.descendedAffineGroupOfChartFlat

#print axioms Module.Flat.of_inf_eq_bot_of_chart_flat
#print axioms Module.Flat.of_finset_iInf_eq_bot_of_chart_flat
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.descendedAffineGroupOfChartFlatOnly

#print axioms Module.Flat.inf_smul_top
#print axioms Module.Flat.iInf_smul_top_eq_bot
#print axioms VasiuICM.FamilyModulePatching.exists_representative_of_compatible
#print axioms VasiuICM.FamilyModulePatching.flatBaseEquivCompatibleSMul
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.coordinateEqualizer_equivCompatibleCharts

#print axioms VasiuICM.FamilyAlgebraPatching.flatAlgebraEquivCompatible
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.coordinateEqualizer_ringEquivCompatibleChartAlgebras

#print axioms VasiuICM.FlatSMulIntersectionSharpness.smul_top_inf_ne_inf_smul_top
#print axioms VasiuICM.FlatSMulIntersectionSharpness.not_flat_quotient
