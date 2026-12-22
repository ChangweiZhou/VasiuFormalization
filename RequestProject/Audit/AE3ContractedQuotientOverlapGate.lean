import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3ContractedQuotientFlatness
import RequestProject.Conditional.AE3RepresentedGlobalInput
import RequestProject.Conditional.AE3RepresentedRootCoverQuotientDescent

/-!
# Focused gate for contracted-quotient criteria and represented overlaps

This gate pins the P2 represented path from honest flatness criteria on the
actual contracted quotients through component packaging and represented
overlap recovery.  It is intentionally separate from the full semantic-gate
harness.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedAE3ContractedQuotientOverlap

private partial def isAffineGroupPredicateType (e : Expr) : Bool :=
  match e with
  | .forallE _ domain body _ =>
      ((constsOf domain).contains `VasiuICM.AffineGroupHopf && isPropSort body) ||
        isAffineGroupPredicateType body
  | .mdata _ body => isAffineGroupPredicateType body
  | _ => false

private partial def hasAffineGroupPredicateParameter (e : Expr) : Bool :=
  match e with
  | .forallE _ domain body _ =>
      isAffineGroupPredicateType domain || hasAffineGroupPredicateParameter body
  | .mdata _ body => hasAffineGroupPredicateParameter body
  | _ => false

private def guardedModules : List Name :=
  [`RequestProject.Conditional.AE3ContractedQuotientFlatness,
   `RequestProject.Conditional.AE3RepresentedOverlapRecovery,
   `RequestProject.Conditional.AE3RepresentedGlobalInput,
   `RequestProject.Conditional.AE3RepresentedRootCoverQuotientDescent]

run_cmd liftTermElabM do
  let env <- getEnv
  for needed in
      [`VasiuICM.PiContractedQuotientFlatness.MaximalLocalizationFree,
       `VasiuICM.PiContractedQuotientFlatness.flat_of_maximalLocalizationFree,
       `VasiuICM.PiContractedQuotientFlatness.maximalLocalizationFree_of_free,
       `VasiuICM.PiContractedQuotientFlatness.flat_of_smooth,
       `VasiuICM.AE3RepresentedPiClosure.flatClosureDataOfH0PrimeFlatOfSmooth,
       `VasiuICM.AE3RepresentedPiClosure.flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree,
       `VasiuICM.AE3RepresentedComponentPiClosure.flatClosureDataOfH0PrimeFlatOfSmooth,
       `VasiuICM.AE3RepresentedComponentPiClosure.flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree,
       `VasiuICM.AE3RepresentedComponentPiClosure.toComponentClosureData,
       `VasiuICM.AE3RepresentedComponentPiClosure.toComponentClosureDataOfFlat,
       `VasiuICM.AffineGroupHopf.ClosedSubgroup.transport_injective,
       `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence,
       `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellIdentifications,
       `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence.ofIdentifications,
       `VasiuICM.AE3RepresentedComponentPiClosure.fullGroups_equal,
       `VasiuICM.AE3RepresentedComponentPiClosure.reducedGroups_equal_of_full,
       `VasiuICM.AE3RepresentedComponentPiClosure.toReducedEqualityDataOfFull,
       `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentData,
       `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentDataOfReduced,
       `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentDataOfIdentifications,
       `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentDataOfReducedIdentifications,
       `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality,
       `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality_ofReduced,
       `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality_ofIdentifications,
       `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality_ofReducedIdentifications,
       `VasiuICM.AE3RepresentedComponentPiClosure.descendedAffineGroupOfRootCoverFamilyIdentifications] do
    unless env.contains needed do
      throwError "focused quotient/overlap regression: `{needed}` is missing"

/-! The two criteria must be stated on the actual contracted quotient. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some localInfo :=
      env.find? `VasiuICM.PiContractedQuotientFlatness.MaximalLocalizationFree
    | throwError "focused quotient/overlap regression: maximal-local criterion missing"
  let some localVal := (localInfo.value? (allowOpaque := true))
    | throwError "focused quotient/overlap regression: maximal-local criterion became opaque"
  let localUsed := constsOf localVal
  unless localUsed.contains ``Module.Free &&
      localUsed.contains ``Localization.AtPrime &&
      localUsed.contains ``LocalizedModule &&
      localUsed.contains
        `VasiuICM.PiGenericFibreSubgroupData.closureQuotient do
    throwError "focused quotient/overlap regression: maximal-local criterion must require \
      freeness of the actual localized contracted quotient"

  let some smoothInfo :=
      env.find? `VasiuICM.PiContractedQuotientFlatness.flat_of_smooth
    | throwError "focused quotient/overlap regression: smooth criterion missing"
  let smoothTypeUsed := constsOf smoothInfo.type
  unless smoothTypeUsed.contains ``Algebra.Smooth &&
      smoothTypeUsed.contains
        `VasiuICM.PiGenericFibreSubgroupData.closureQuotient do
    throwError "focused quotient/overlap regression: smoothness must be imposed on the \
      actual contracted quotient"
  let some smoothVal := (smoothInfo.value? (allowOpaque := true))
    | throwError "focused quotient/overlap regression: smooth-flat derivation became opaque"
  unless (constsOf smoothVal).contains ``Algebra.Smooth.flat do
    throwError "focused quotient/overlap regression: smoothness no longer derives flatness \
      through Mathlib's `Algebra.Smooth.flat`"

/-! Maximal-local freeness must use Mathlib's genuine local-to-global theorem. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some localFlatVal :=
      (env.find?
        `VasiuICM.PiContractedQuotientFlatness.flat_of_maximalLocalizationFree).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: local-to-global proof became opaque"
  let used := constsOf localFlatVal
  unless used.contains ``Module.flat_of_localized_maximal &&
      used.contains ``Module.flat_iff_of_isLocalization &&
      used.contains ``Module.Flat.of_free do
    throwError "focused quotient/overlap regression: maximal-local freeness must derive \
      flatness through localization and freeness"

  let some witnessVal :=
      (env.find?
        `VasiuICM.PiContractedQuotientFlatness.maximalLocalizationFree_of_free).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: free non-vacuity witness became opaque"
  unless (constsOf witnessVal).contains ``Module.free_of_isLocalizedModule do
    throwError "focused quotient/overlap regression: global freeness must witness the \
      maximal-local criterion by localizing a basis"

/-! Both criteria must feed the represented flat-closure constructors, and
the resulting Hopf closure must still build the component package. -/
run_cmd liftTermElabM do
  let env <- getEnv
  for n in
      [`VasiuICM.AE3RepresentedPiClosure.flatClosureDataOfH0PrimeFlatOfSmooth,
       `VasiuICM.AE3RepresentedPiClosure.flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree,
       `VasiuICM.AE3RepresentedComponentPiClosure.flatClosureDataOfH0PrimeFlatOfSmooth,
       `VasiuICM.AE3RepresentedComponentPiClosure.flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree] do
    let some info := env.find? n
      | throwError "focused quotient/overlap regression: `{n}` is missing"
    let typeUsed := constsOf info.type
    unless typeUsed.contains `VasiuICM.PiFlatClosureGroupData do
      throwError "focused quotient/overlap regression: `{n}` does not return flat Hopf \
        closure data"
  for n in
      [`VasiuICM.AE3RepresentedPiClosure.flatClosureDataOfH0PrimeFlatOfSmooth,
       `VasiuICM.AE3RepresentedComponentPiClosure.flatClosureDataOfH0PrimeFlatOfSmooth] do
    let some info := env.find? n
      | throwError "focused quotient/overlap regression: `{n}` is missing"
    unless (constsOf info.type).contains
        `VasiuICM.PiGenericFibreSubgroupData.closureQuotient do
      throwError "focused quotient/overlap regression: `{n}` is not smoothness of the \
        actual contracted quotient"
  for n in
      [`VasiuICM.AE3RepresentedPiClosure.flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree,
       `VasiuICM.AE3RepresentedComponentPiClosure.flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree] do
    let some info := env.find? n
      | throwError "focused quotient/overlap regression: `{n}` is missing"
    unless (constsOf info.type).contains
        `VasiuICM.PiContractedQuotientFlatness.MaximalLocalizationFree do
      throwError "focused quotient/overlap regression: `{n}` is not indexed by the named \
        maximal localization criterion on the actual closure datum"

  let some componentInfo :=
      env.find? `VasiuICM.AE3RepresentedComponentPiClosure.toComponentClosureData
    | throwError "focused quotient/overlap regression: component migration missing"
  unless (constsOf componentInfo.type).contains
      `VasiuICM.AE3RepresentedComponentPiClosure.HasHopfClosure do
    throwError "focused quotient/overlap regression: component packaging must consume the \
      actual chartwise Hopf-closure derivation"
  let some componentFlatInfo :=
      env.find? `VasiuICM.AE3RepresentedComponentPiClosure.toComponentClosureDataOfFlat
    | throwError "focused quotient/overlap regression: flat component migration is missing"
  let componentFlatTypeUsed := constsOf componentFlatInfo.type
  unless componentFlatTypeUsed.contains ``Module.Flat &&
      componentFlatTypeUsed.contains
        `VasiuICM.AE3RepresentedPiClosure.H0PrimeFlat &&
      componentFlatTypeUsed.contains `VasiuICM.ComponentAE3Groups.ComponentClosureData do
    throwError "focused quotient/overlap regression: the substantive flatness hypotheses no \
      longer construct the actual component package"

/-! Reduced comparison must reflect equality through transport injectivity. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some reducedVal :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.reducedGroups_equal).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: reduced equality became opaque"
  unless (constsOf reducedVal).contains
      `VasiuICM.AffineGroupHopf.ClosedSubgroup.transport_injective do
    throwError "focused quotient/overlap regression: reduced equality must be reflected \
      through injectivity of represented subgroup transport"

/-! Full overlap equality is pinned to the represented big-cell theorem, and
the reduced equality must be its scalar extension. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some fullVal :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.fullGroups_equal).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: full-overlap equality became opaque"
  let fullUsed := constsOf fullVal
  unless fullUsed.contains
        `VasiuICM.SGA3RepresentedBigCellData.closedSubgroups_eq &&
      fullUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence.subgroup₁_eq &&
      fullUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence.subgroup₂_eq &&
      fullUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence.commonTorus do
    throwError "focused quotient/overlap regression: full equality must identify the actual \
      overlap subgroups and invoke the represented big-cell theorem"

  let some reducedOfFullVal :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.reducedGroups_equal_of_full).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: full-to-reduced theorem became opaque"
  let reducedUsed := constsOf reducedOfFullVal
  unless reducedUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.fullGroups_equal &&
      reducedUsed.contains
        `VasiuICM.AffineGroupHopf.ClosedSubgroup.baseChange do
    throwError "focused quotient/overlap regression: reduced overlap equality must be the \
      base change of the already proved full-overlap equality"

/-! The represented global input must assemble all overlap fields from the
same full big-cell evidence. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some globalVal :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentData).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: represented global input became opaque"
  let globalUsed := constsOf globalVal
  let some globalInfo :=
      env.find? `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentData
    | throwError "focused quotient/overlap regression: represented global input is missing"
  let globalTypeUsed := constsOf globalInfo.type
  unless globalTypeUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence &&
      globalTypeUsed.contains `VasiuICM.CorrectedAE3Global.INDTwoComponentData do
    throwError "focused quotient/overlap regression: full represented big-cell evidence no \
      longer constructs the actual two-component global input"
  unless globalUsed.contains
      `VasiuICM.AE3RepresentedComponentPiClosure.commonAmbientData do
    throwError "focused quotient/overlap regression: global input no longer constructs the \
      represented common ambient"
  unless globalUsed.contains
      `VasiuICM.AE3RepresentedComponentPiClosure.toNilpotentThickeningRecoveryTheorem do
    throwError "focused quotient/overlap regression: global input no longer constructs the \
      thickening recovery theorem from full-overlap evidence"
  let some overlapVal :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: represented global equality became opaque"
  unless (constsOf overlapVal).contains
      `VasiuICM.AE3RepresentedComponentPiClosure.fullGroups_equal do
    throwError "focused quotient/overlap regression: global overlap equality must remain \
      linked to the full represented big-cell theorem"
  let some globalReducedInfo :=
      env.find? `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentDataOfReduced
    | throwError "focused quotient/overlap regression: reduced global input is missing"
  let globalReducedTypeUsed := constsOf globalReducedInfo.type
  unless globalReducedTypeUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.ReducedBigCellEvidence &&
      globalReducedTypeUsed.contains `VasiuICM.OverlapAE3Groups.NilpotentThickeningRecoveryTheorem &&
      globalReducedTypeUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.commonAmbientData &&
      globalReducedTypeUsed.contains `VasiuICM.CorrectedAE3Global.INDTwoComponentData do
    throwError "focused quotient/overlap regression: reduced global input must expose \
      reduced big-cell evidence, the canonical common ambient, and the named thickening theorem"
  let some overlapReducedVal :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality_ofReduced).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: reduced global equality became opaque"
  let overlapReducedUsed := constsOf overlapReducedVal
  unless overlapReducedUsed.contains `VasiuICM.OverlapAE3Groups.fullOverlapEquality &&
      overlapReducedUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.toReducedEqualityData do
    throwError "focused quotient/overlap regression: reduced global equality must apply \
      the named nilpotent-thickening theorem to the represented reduced equality"
  let some globalIdsInfo :=
      env.find? `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentDataOfIdentifications
    | throwError "focused quotient/overlap regression: source-shaped global input is missing"
  let globalIdsTypeUsed := constsOf globalIdsInfo.type
  unless globalIdsTypeUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellIdentifications &&
      globalIdsTypeUsed.contains `VasiuICM.AE3NormalizedRootRecoveryData &&
      globalIdsTypeUsed.contains `VasiuICM.SGA3RepresentedBigCellData &&
      globalIdsTypeUsed.contains `VasiuICM.CorrectedAE3Global.INDTwoComponentData do
    throwError "focused quotient/overlap regression: source-shaped global input must expose \
      normalized roots, a represented SGA 3 big cell, and named full-overlap identifications"
  let some globalIdsVal := (globalIdsInfo.value? (allowOpaque := true))
    | throwError "focused quotient/overlap regression: source-shaped global input became opaque"
  let globalIdsUsed := constsOf globalIdsVal
  unless globalIdsUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence.ofIdentifications &&
      globalIdsUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentData do
    throwError "focused quotient/overlap regression: source-shaped global input must build \
      full-overlap evidence internally before constructing the IND input"
  let some overlapIdsVal :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality_ofIdentifications).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: source-shaped global equality became opaque"
  let overlapIdsUsed := constsOf overlapIdsVal
  unless overlapIdsUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence.ofIdentifications &&
      overlapIdsUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality do
    throwError "focused quotient/overlap regression: source-shaped global equality must \
      reduce to the represented full-overlap theorem"
  let some globalReducedIdsInfo :=
      env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentDataOfReducedIdentifications
    | throwError "focused quotient/overlap regression: source-shaped reduced global input is missing"
  let globalReducedIdsTypeUsed := constsOf globalReducedIdsInfo.type
  unless globalReducedIdsTypeUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.ReducedBigCellIdentifications &&
      globalReducedIdsTypeUsed.contains `VasiuICM.AE3NormalizedRootRecoveryData &&
      globalReducedIdsTypeUsed.contains `VasiuICM.SGA3RepresentedBigCellData &&
      globalReducedIdsTypeUsed.contains
        `VasiuICM.OverlapAE3Groups.NilpotentThickeningRecoveryTheorem do
    throwError "focused quotient/overlap regression: source-shaped reduced global input \
      must expose reduced normalized roots, represented SGA 3 data, named reduced \
      identifications, and the thickening theorem"
  let some globalReducedIdsVal := (globalReducedIdsInfo.value? (allowOpaque := true))
    | throwError "focused quotient/overlap regression: source-shaped reduced global input became opaque"
  let globalReducedIdsUsed := constsOf globalReducedIdsVal
  unless globalReducedIdsUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.ReducedBigCellEvidence.ofIdentifications &&
      globalReducedIdsUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.toINDTwoComponentDataOfReduced do
    throwError "focused quotient/overlap regression: source-shaped reduced global input \
      must build reduced evidence internally before constructing the IND input"
  let some overlapReducedIdsVal :=
      (env.find?
        `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality_ofReducedIdentifications).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused quotient/overlap regression: source-shaped reduced global equality became opaque"
  let overlapReducedIdsUsed := constsOf overlapReducedIdsVal
  unless overlapReducedIdsUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.ReducedBigCellEvidence.ofIdentifications &&
      overlapReducedIdsUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.representedIND_overlapEquality_ofReduced do
    throwError "focused quotient/overlap regression: source-shaped reduced global equality \
      must reduce to the reduced-overlap plus thickening theorem path"

/-! The root-cover descent API must also start from the source-shaped full
overlap boundary and build the full big-cell evidence internally. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let decl :=
    `VasiuICM.AE3RepresentedComponentPiClosure.descendedAffineGroupOfRootCoverFamilyIdentifications
  let some info := env.find? decl
    | throwError "focused quotient/overlap regression: source-shaped root-cover descent \
      constructor is missing"
  let typeUsed := constsOf info.type
  unless typeUsed.contains `VasiuICM.AE3NormalizedRootRecoveryData &&
      typeUsed.contains `VasiuICM.SGA3RepresentedBigCellData &&
      typeUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellIdentifications &&
      typeUsed.contains `VasiuICM.AffineGroupHopf do
    throwError "focused quotient/overlap regression: source-shaped root-cover descent must \
      expose normalized roots, a represented SGA 3 big cell, named full-overlap \
      identifications, and return the descended affine group"
  let some val := (info.value? (allowOpaque := true))
    | throwError "focused quotient/overlap regression: source-shaped root-cover descent \
      became opaque"
  let used := constsOf val
  unless used.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence.ofIdentifications &&
      used.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.descendedAffineGroupOfRootCoverFamily do
    throwError "focused quotient/overlap regression: source-shaped root-cover descent must \
      build full-overlap evidence internally before calling root-cover descent"

/-! Anti-regression: these represented modules may not acquire a naked
`Module.Flat` structure field or a caller-selectable affine-group predicate. -/
run_cmd liftTermElabM do
  let env <- getEnv
  for mod in guardedModules do
    for n in declsInModule env mod do
      let some info := env.find? n | continue
      if (env.getProjectionFnInfo? n).isSome &&
          (constsOf info.type).contains ``Module.Flat then
        throwError "focused quotient/overlap regression: `{n}` is a naked Module.Flat \
          structure field"
      if hasAffineGroupPredicateParameter info.type then
        throwError "focused quotient/overlap regression: `{n}` accepts an arbitrary \
          `AffineGroupHopf → Prop` predicate"

end Moonenv.FocusedAE3ContractedQuotientOverlap
