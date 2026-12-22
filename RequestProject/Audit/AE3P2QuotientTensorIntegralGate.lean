import RequestProject.Audit.EnvironmentGates
import RequestProject.Concrete.TwoIdealQuotientEqualizer
import RequestProject.Conditional.AE3RepresentedQuotientAmalgam
import RequestProject.Conditional.AE3TwoComponentBaseEffectivity
import RequestProject.Conditional.AE3FiniteFreeSource
import RequestProject.Conditional.AE3PiContractedFactorization
import RequestProject.Conditional.AE3RepresentedIntegralH0Closure
import RequestProject.Conditional.AE3RepresentedStrictHenselianDescent
import RequestProject.Conditional.AE3H0PrimeRootBigCellSmoothness
import RequestProject.Conditional.AE3TensorEqualizerHopfDescent

/-!
# Focused gate for quotient-indexed P2 effectivity

This gate pins the corrected quotient bases, concrete two-component scalar
equalizer, target-family tensor lift, finite-free source, integral `H0'`
closure, and its strict-henselian adapter.  It intentionally makes no claim
that the old common-base represented pilot models the quotient charts.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedAE3P2QuotientTensorIntegral

private partial def hasBinderNamed (forbidden : List Name) : Expr → Bool
  | .forallE n _ body _ => forbidden.contains n || hasBinderNamed forbidden body
  | .mdata _ body => hasBinderNamed forbidden body
  | _ => false

run_cmd liftTermElabM do
  let env <- getEnv
  for needed in
      [`VasiuICM.TwoIdealQuotientEqualizer.baseEquivCompatible,
       `VasiuICM.QuotientBaseGeometry.ComponentIdealFamily.selected_inf_eq_bot,
       `VasiuICM.QuotientBaseGeometry.ComponentIdealFamily.baseEquivTwoComponentEqualizer,
       `VasiuICM.AE3RepresentedComponentPiClosure.quotientLocalGroup,
       `VasiuICM.AE3RepresentedComponentPiClosure.quotientOverlapGroup,
       `VasiuICM.AE3RepresentedComponentPiClosure.quotientRestrictLeft,
       `VasiuICM.AE3RepresentedComponentPiClosure.quotientRestrictRight,
       `VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram,
       `VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.ofRootCoverFamilyIdentifications,
       `VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.baseEqualizerEquiv,
       `VasiuICM.TensorTargetDescent.Effectivity,
       `VasiuICM.TensorTargetDescent.ComultiplicationInRange,
       `VasiuICM.TensorTargetDescent.TensorEvaluationsJointlyInjective,
       `VasiuICM.TensorTargetDescent.effectivity_of_inRange_of_jointlyInjective,
       `VasiuICM.TensorTargetDescent.liftAlgHom,
       `VasiuICM.QuotientIndexedTensorDescent.tensorEvaluation,
       `VasiuICM.QuotientIndexedTensorDescent.Effectivity,
       `VasiuICM.QuotientIndexedTensorDescent.liftAlgHom,
       `VasiuICM.PiLocalizedAE3Group.FiniteFreeSourceData,
       `VasiuICM.PiLocalizedAE3Group.FiniteFreeSourceData.toFreeSourceData,
       `VasiuICM.PiGenericFibreSubgroupData.quotientAlgHomOfLocalized,
       `VasiuICM.AE3RepresentedIntegralH0Closure.integralAmbient0,
       `VasiuICM.AE3RepresentedIntegralH0Closure.genericIdeal,
       `VasiuICM.AE3RepresentedIntegralH0Closure.closureInput,
       `VasiuICM.AE3RepresentedIntegralH0Closure.schematicClosureIdeal,
       `VasiuICM.AE3RepresentedIntegralH0Closure.closedSubgroup,
       `VasiuICM.CorrectedAE3Global.representedStrictHenselianDescentBoundary,
       `VasiuICM.H0PrimeRootBigCell.contractedRootBuiltBigCellMap,
       `VasiuICM.H0PrimeRootBigCell.flatClosureDataOfRootBigCellCover,
       `VasiuICM.H0PrimeRootBigCell.representedGlobalHasHopfClosure,
       `VasiuICM.H0PrimeRootBigCell.representedComponentHasHopfClosure] do
    unless env.contains needed do
      throwError "focused quotient/tensor/integral regression: `{needed}` is missing"

/-! Local and overlap objects must be built over their actual quotient bases. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some localScalar :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.quotientLocalScalarMap).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: local scalar map opaque"
  let localUsed := constsOf localScalar
  unless localUsed.contains
        `VasiuICM.QuotientBaseGeometry.componentBase &&
      localUsed.contains `VasiuICM.QuotientBaseGeometry.componentQuotient do
    throwError "focused quotient/tensor/integral regression: local charts no longer use the \
      actual component quotient base"

  let some overlapScalar :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.quotientOverlapScalarMap).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: overlap scalar map opaque"
  let overlapUsed := constsOf overlapScalar
  unless overlapUsed.contains `VasiuICM.OverlapAE3Groups.OverlapRing &&
      overlapUsed.contains `VasiuICM.QuotientBaseGeometry.overlapIdeal do
    throwError "focused quotient/tensor/integral regression: overlaps no longer use the \
      actual quotient by the sum ideal"

  -- The chart restrictions are packaged in two layers: the cross-base data
  -- `quotientRestrict?Data`, built from the canonical
  -- `quotientScalarExtensionHom`, and the plain ring homomorphism obtained
  -- from it.  Both layers, and the canonicity of the underlying scalar
  -- extension, are checked here.
  for (n, dataName) in
      [(`VasiuICM.AE3RepresentedComponentPiClosure.quotientRestrictLeft,
        `VasiuICM.AE3RepresentedComponentPiClosure.quotientRestrictLeftData),
       (`VasiuICM.AE3RepresentedComponentPiClosure.quotientRestrictRight,
        `VasiuICM.AE3RepresentedComponentPiClosure.quotientRestrictRightData)] do
    let some val := (env.find? n).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
      | throwError "focused quotient/tensor/integral regression: `{n}` became opaque"
    unless (constsOf val).contains dataName do
      throwError "focused quotient/tensor/integral regression: `{n}` is not the ring \
        homomorphism of the canonical cross-base restriction `{dataName}`"
    let some dataVal := (env.find? dataName).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
      | throwError "focused quotient/tensor/integral regression: `{dataName}` became opaque"
    -- On the source-ordered reduced-overlap path the right restriction reaches
    -- the canonical scalar extension through the equality-indexed constructor
    -- `quotientRestrictRightDataOfEquality`, so one indirection step is allowed.
    let canonical := `VasiuICM.AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom
    let reachesCanonical :=
      (constsOf dataVal).contains canonical ||
        (constsOf dataVal).toList.any fun c =>
          match (env.find? c).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true)) with
          | some cval => (constsOf cval).contains canonical
          | none => false
    unless reachesCanonical do
      throwError "focused quotient/tensor/integral regression: `{dataName}` is not the \
        canonical quotient/base-change restriction"

  let some scalarExtensionVal :=
      (env.find?
        `VasiuICM.AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: quotient scalar extension \
        became opaque"
  unless (constsOf scalarExtensionVal).contains
      `VasiuICM.AffineGroupHopf.ClosedSubgroup.quotToBaseChangeQuot do
    throwError "focused quotient/tensor/integral regression: the quotient scalar extension \
      is no longer built from the canonical quotient/base-change comparison"

/-! The quotient-indexed module must not construct or return the old
common-base represented pilot. -/
run_cmd liftTermElabM do
  let env <- getEnv
  for n in declsInModule env `RequestProject.Conditional.AE3RepresentedQuotientAmalgam do
    let some info := env.find? n | continue
    if (constsOf info.type).contains `VasiuICM.AE3RepresentedAmalgamPilot then
      throwError "focused quotient/tensor/integral regression: `{n}` claims an old \
        common-base represented pilot"
    if let some val := (info.value? (allowOpaque := true)) then
      if (constsOf val).contains `VasiuICM.AE3RepresentedAmalgamPilot then
        throwError "focused quotient/tensor/integral regression: `{n}` constructs an old \
          common-base represented pilot"

/-! The two-chart quotient diagram must have a source-shaped constructor that
assembles full-overlap evidence internally from normalized roots, a represented
SGA 3 big cell, and named pullback/torus identifications. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let decl :=
    `VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.ofRootCoverFamilyIdentifications
  let some info := env.find? decl
    | throwError "focused quotient/tensor/integral regression: source-shaped two-chart \
      constructor missing"
  let typeUsed := constsOf info.type
  unless typeUsed.contains `VasiuICM.AE3NormalizedRootRecoveryData &&
      typeUsed.contains `VasiuICM.SGA3RepresentedBigCellData &&
      typeUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellIdentifications do
    throwError "focused quotient/tensor/integral regression: source-shaped two-chart \
      constructor must expose normalized roots, a represented SGA 3 big cell, and \
      named full-overlap identifications"
  let some val := (info.value? (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: source-shaped two-chart \
      constructor became opaque"
  let used := constsOf val
  unless used.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence.ofIdentifications &&
      used.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram.ofRootCoverFamily do
    throwError "focused quotient/tensor/integral regression: source-shaped two-chart \
      constructor must build full-overlap evidence internally before constructing \
      the quotient diagram"

/-! The scalar equalizer must be derived from the exhaustive two-component
intersection theorem and the concrete two-ideal equalizer. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some selectedVal :=
      (env.find?
        `VasiuICM.QuotientBaseGeometry.ComponentIdealFamily.selected_inf_eq_bot).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: selected intersection opaque"
  unless (constsOf selectedVal).contains
      `VasiuICM.TwoIdealQuotientEqualizer.inf_eq_iInf_of_exhaustive do
    throwError "focused quotient/tensor/integral regression: binary intersection is no \
      longer derived from exhaustivity"

  let some baseVal :=
      (env.find?
        `VasiuICM.QuotientBaseGeometry.ComponentIdealFamily.baseEquivTwoComponentEqualizer).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: base equalizer opaque"
  let baseUsed := constsOf baseVal
  unless baseUsed.contains
        `VasiuICM.TwoIdealQuotientEqualizer.baseEquivCompatible &&
      baseUsed.contains
        `VasiuICM.QuotientBaseGeometry.ComponentIdealFamily.selected_inf_eq_bot do
    throwError "focused quotient/tensor/integral regression: base equalizer is no longer \
      the derived two-ideal equivalence"

/-! Tensor descent must use the native target family.  Effectivity is exactly
range plus joint injectivity, and `liftAlgHom` is constructed from uniqueness. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some quotientTargetInfo :=
      env.find? `VasiuICM.QuotientIndexedTensorDescent.tensorEvaluation
    | throwError "focused quotient/tensor/integral regression: quotient tensor map missing"
  let some targetVal := (quotientTargetInfo.value? (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: quotient tensor map opaque"
  let targetUsed := constsOf targetVal
  unless targetUsed.contains ``Algebra.TensorProduct.lift &&
      targetUsed.contains ``Algebra.TensorProduct.includeLeft &&
      targetUsed.contains ``Algebra.TensorProduct.includeRight do
    throwError "focused quotient/tensor/integral regression: global tensor no longer maps \
      canonically to the native quotient-base tensor"

  let some effectVal :=
      (env.find?
        `VasiuICM.TensorTargetDescent.effectivity_of_inRange_of_jointlyInjective).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: tensor criterion opaque"
  let effectUsed := constsOf effectVal
  unless effectUsed.contains `VasiuICM.TensorTargetDescent.ComultiplicationInRange &&
      effectUsed.contains
        `VasiuICM.TensorTargetDescent.TensorEvaluationsJointlyInjective do
    throwError "focused quotient/tensor/integral regression: unique tensor lift is no \
      longer derived from range plus joint injectivity"

  let some liftVal :=
      (env.find? `VasiuICM.TensorTargetDescent.liftAlgHom).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: tensor lift opaque"
  unless (constsOf liftVal).contains `VasiuICM.TensorTargetDescent.liftFun do
    throwError "focused quotient/tensor/integral regression: algebra laws of the tensor \
      lift are no longer forced by uniqueness"

/-! Finite freeness chooses the coordinate basis internally. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let fields :=
    getStructureFields env `VasiuICM.PiLocalizedAE3Group.FiniteFreeSourceData
  unless fields == #[`H0Prime, `projector0, `projector0_idempotent] do
    throwError "focused quotient/tensor/integral regression: finite-free source regained a \
      caller-selected basis or decorative field"
  let some sourceVal :=
      (env.find?
        `VasiuICM.PiLocalizedAE3Group.FiniteFreeSourceData.toFreeSourceData).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: finite-free adapter opaque"
  unless (constsOf sourceVal).contains ``Module.Free.chooseBasis do
    throwError "focused quotient/tensor/integral regression: finite-free adapter no longer \
      uses Mathlib's internal basis choice"

/-! Integral H0 ambient, ideal, contraction, and closed subgroup are actual
constructions, and integral factorization uses the contracted ideal theorem. -/
run_cmd liftTermElabM do
  let env <- getEnv
  for pair in
      [(`VasiuICM.AE3RepresentedIntegralH0Closure.integralAmbient0,
          `VasiuICM.GeneralLinearCoordinate.affineGroup),
       (`VasiuICM.AE3RepresentedIntegralH0Closure.genericIdeal,
          `VasiuICM.HopfIdeal.map),
       (`VasiuICM.AE3RepresentedIntegralH0Closure.closureInput,
          `VasiuICM.PiGenericFibreSubgroupData.ofFlat),
       (`VasiuICM.AE3RepresentedIntegralH0Closure.schematicClosureIdeal,
          `VasiuICM.PiGenericFibreSubgroupData.contractedIdeal),
       (`VasiuICM.AE3RepresentedIntegralH0Closure.closedSubgroup,
          `VasiuICM.PiContractedClosureData.toClosedSubgroup)] do
    let some val := (env.find? pair.1).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
      | throwError "focused quotient/tensor/integral regression: `{pair.1}` opaque"
    unless (constsOf val).contains pair.2 do
      throwError "focused quotient/tensor/integral regression: `{pair.1}` lost construction \
        dependency `{pair.2}`"

  let some factorVal :=
      (env.find?
        `VasiuICM.PiGenericFibreSubgroupData.quotientAlgHomOfLocalized).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: contraction factor opaque"
  unless (constsOf factorVal).contains
      `VasiuICM.PiGenericFibreSubgroupData.quotientRingHomOfLocalized do
    throwError "focused quotient/tensor/integral regression: algebra factorization no longer \
      comes from the actual contracted quotient"

/-! The updated root map must factor through that contracted quotient, and
the closure constructors must use the actual root-built cover. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some contractedVal :=
      (env.find?
        `VasiuICM.H0PrimeRootBigCell.contractedRootBuiltBigCellMap).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: contracted root map opaque"
  unless (constsOf contractedVal).contains
      `VasiuICM.PiGenericFibreSubgroupData.quotientAlgHomOfLocalized do
    throwError "focused quotient/tensor/integral regression: root-built map no longer \
      factors through the actual contraction"

  let some closureVal :=
      (env.find?
        `VasiuICM.H0PrimeRootBigCell.hasHopfClosureOfRootBigCellCover).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: root-cover closure opaque"
  unless (constsOf closureVal).contains
      `VasiuICM.H0PrimeRootBigCell.flatClosureDataOfRootBigCellCover do
    throwError "focused quotient/tensor/integral regression: root-cover coideal descent no \
      longer comes from its flat closure data"

  let some globalVal :=
      (env.find?
        `VasiuICM.H0PrimeRootBigCell.representedGlobalHasHopfClosure).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: global root closure opaque"
  let globalUsed := constsOf globalVal
  unless globalUsed.contains
        `VasiuICM.AE3RepresentedPiClosure.hasHopfClosureOfH0PrimeFlatOfSmooth &&
      globalUsed.contains
        `VasiuICM.H0PrimeRootBigCell.RootBigCellPrincipalCover.smooth do
    throwError "focused quotient/tensor/integral regression: global root closure lost the \
      constructed principal-cover route"

/-! The strict adapter may ask only for the remaining comparison and
reductivity descent data; it may not regain supplied ambient/closure/generic
objects or a generic-ideal equality. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some strictInfo :=
      env.find? `VasiuICM.CorrectedAE3Global.representedStrictHenselianDescentBoundary
    | throwError "focused quotient/tensor/integral regression: strict adapter missing"
  if hasBinderNamed
      [`ambient0Integral, `closure0, `genericAmbientEquiv, `genericIdeal_eq,
       `ambient, `closure, `genericEquality] strictInfo.type then
    throwError "focused quotient/tensor/integral regression: strict adapter regained a \
      supplied ambient, closure, generic equivalence, or generic equality"
  let some strictVal := (strictInfo.value? (allowOpaque := true))
    | throwError "focused quotient/tensor/integral regression: strict adapter opaque"
  let strictUsed := constsOf strictVal
  unless strictUsed.contains
        `VasiuICM.AE3RepresentedIntegralH0Closure.integralAmbient0 &&
      strictUsed.contains `VasiuICM.AE3RepresentedIntegralH0Closure.closedSubgroup &&
      strictUsed.contains
        `VasiuICM.AE3RepresentedIntegralH0Closure.ambientGenericEquiv &&
      strictUsed.contains
        `VasiuICM.AE3RepresentedIntegralH0Closure.closedSubgroup_genericIdeal_eq do
    throwError "focused quotient/tensor/integral regression: strict adapter no longer fills \
      its integral and generic fields from represented constructions"

end Moonenv.FocusedAE3P2QuotientTensorIntegral
