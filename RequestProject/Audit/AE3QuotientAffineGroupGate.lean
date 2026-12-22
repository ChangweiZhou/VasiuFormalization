import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3RepresentedQuotientAffineGroup

/-!
# Focused gate for the descended quotient-indexed affine group

This gate pins the P2 milestone constructed in
`RequestProject/Conditional/AE3RepresentedQuotientAffineGroup.lean`: an actual
`AffineGroupHopf R` whose coordinate algebra is the constructed two-chart
coordinate equalizer.

It checks that

* the bialgebra, Hopf algebra and affine group are really constructed from the
  descended comultiplication, counit and antipode;
* the counit and antipode overlap equations are *theorems*, not hypotheses, of
  the final construction;
* no affine-group effectivity predicate and no Hopf structure on the equalizer
  occurs in the type of the final construction; and
* the chart base-change comparison is the represented Milnor comparison.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedAE3QuotientAffineGroup

private def diag : Name :=
  `VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

/-- The constants occurring in the value of `n`, together with those occurring
in the auxiliary proof declarations that Lean extracted out of it. -/
private def deepConsts (env : Environment) (n : Name) : NameSet := Id.run do
  let some val := (env.find? n).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true)) | return {}
  let direct := constsOf val
  let mut acc := direct
  for m in direct.toList do
    if n.isPrefixOf m then
      if let some v2 := (env.find? m).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true)) then
        for k in (constsOf v2).toList do
          acc := acc.insert k
  return acc

run_cmd liftTermElabM do
  let env ← getEnv
  for needed in
      [diag ++ `descendedBialgebra,
       diag ++ `descendedHopfAlgebra,
       diag ++ `descendedAffineGroup,
       diag ++ `descendedAffineGroupOfFlat,
       diag ++ `descendedAffineGroupOfProjective,
       diag ++ `descendedAffineGroupOfSmooth,
       diag ++ `descendedAffineGroupOfRootBigCellPrincipalCover,
       diag ++ `counitOverlapCompatibility_proved,
       diag ++ `antipodeOverlapCompatibility_proved,
       diag ++ `descendedComul_counit_left,
       diag ++ `descendedComul_counit_right,
       diag ++ `descendedComul_coassoc_algHom,
       diag ++ `chartCoordinateBaseChangeEquiv,
       diag ++ `nativeTensorComparison_lTensor_descendedComul,
       diag ++ `chartCounit_nativeCoordinateComparison,
       diag ++ `chartAntipode_nativeCoordinateComparison,
       diag ++ `descendedCounit_unique,
       diag ++ `descendedAntipode_unique,
       diag ++ `descendedComul_unique] do
    unless env.contains needed do
      throwError "focused quotient affine-group regression: `{needed}` is missing"

/-! The bialgebra must be assembled by `Bialgebra.ofAlgHom` from the descended
comultiplication and counit, with all three structure equations proved here. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some bialgVal := (env.find? (diag ++ `descendedBialgebra)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient affine-group regression: bialgebra opaque"
  let used := constsOf bialgVal
  unless used.contains ``Bialgebra.ofAlgHom &&
      used.contains (diag ++ `descendedComulAlgHom) &&
      used.contains (diag ++ `descendedCounitAlgHom) &&
      used.contains (diag ++ `descendedComul_coassoc_algHom) &&
      used.contains (diag ++ `descendedComul_counit_left) &&
      used.contains (diag ++ `descendedComul_counit_right) do
    throwError "focused quotient affine-group regression: the descended bialgebra is no \
      longer assembled from the descended operations and their proved laws"

/-! The Hopf algebra must use the descended antipode and the two proved
antipode identities. -/
run_cmd liftTermElabM do
  let env ← getEnv
  unless (env.find? (diag ++ `descendedHopfAlgebra)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true)) |>.isSome do
    throwError "focused quotient affine-group regression: Hopf algebra opaque"
  let used := deepConsts env (diag ++ `descendedHopfAlgebra)
  unless used.contains (diag ++ `descendedAntipode) &&
      used.contains (diag ++ `descended_mul_antipode_rTensor_comul_apply) &&
      used.contains (diag ++ `descended_mul_antipode_lTensor_comul_apply) do
    throwError "focused quotient affine-group regression: the descended Hopf algebra no \
      longer uses the descended antipode and its proved identities"

/-! The final affine group must discharge the counit, antipode and tensor
obligations by theorems, and its type must not mention them. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some info := env.find? (diag ++ `descendedAffineGroupOfFlat)
    | throwError "focused quotient affine-group regression: final construction missing"
  let some val := (info.value? (allowOpaque := true))
    | throwError "focused quotient affine-group regression: final construction opaque"
  let used := constsOf val
  unless used.contains (diag ++ `counitOverlapCompatibility_proved) &&
      used.contains (diag ++ `antipodeOverlapCompatibility_proved) &&
      used.contains (diag ++ `tensorEffectivity_of_flat) do
    throwError "focused quotient affine-group regression: the final affine group no longer \
      discharges the overlap and effectivity obligations by theorems"
  let inType := constsOf info.type
  for forbidden in
      [diag ++ `CounitOverlapCompatibility,
       diag ++ `AntipodeOverlapCompatibility,
       `VasiuICM.AffineGroupDescentEffectivity,
       ``HopfAlgebra, ``Bialgebra] do
    if inType.contains forbidden then
      throwError "focused quotient affine-group regression: `{forbidden}` reappears as a \
        hypothesis of the final affine group"

/-! The overlap compatibilities must come from the constructed restriction
maps, not from supplied data. -/
run_cmd liftTermElabM do
  let env ← getEnv
  for (n, source) in
      [(diag ++ `counitOverlapCompatibility_proved,
        diag ++ `restrictionCounitCompatibility),
       (diag ++ `antipodeOverlapCompatibility_proved,
        diag ++ `restrictionAntipodeCompatibility)] do
    let some val := (env.find? n).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
      | throwError "focused quotient affine-group regression: `{n}` became opaque"
    unless (constsOf val).contains source do
      throwError "focused quotient affine-group regression: `{n}` is no longer derived \
        from `{source}`"

/-! The chart base-change equivalence must be the represented Milnor
comparison, proved bijective rather than assumed. -/
run_cmd liftTermElabM do
  let env ← getEnv
  unless (env.find? (diag ++ `chartCoordinateBaseChangeEquiv)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true)) |>.isSome do
    throwError "focused quotient affine-group regression: base-change equivalence opaque"
  let used := deepConsts env (diag ++ `chartCoordinateBaseChangeEquiv)
  unless used.contains (diag ++ `nativeCoordinateComparison) &&
      used.contains (diag ++ `nativeCoordinateComparisons_bijective) do
    throwError "focused quotient affine-group regression: the chart base-change \
      equivalence is no longer the proved represented Milnor comparison"

end Moonenv.FocusedAE3QuotientAffineGroup

#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.descendedAffineGroupOfFlat
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.nativeTensorComparison_lTensor_descendedComul
