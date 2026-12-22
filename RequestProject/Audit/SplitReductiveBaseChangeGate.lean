import RequestProject.Audit.EnvironmentGates
import RequestProject.Concrete.SplitReductiveBaseChange

/-!
# Focused gate for split-reductive base-change weight transport

This gate pins the repaired algebraic edge in
`Concrete/SplitReductiveBaseChange.lean`: the duplicate torus factor and
three-factor conjugation map commute with base change, and the split
root-weight condition is transported without leaving weight equality as an
extra hypothesis.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedSplitReductiveBaseChange

run_cmd liftTermElabM do
  let env <- getEnv
  for needed in
      [`VasiuICM.duplicateTorusFactor_baseChange,
       `VasiuICM.baseChange_multiplyThreeMaps,
       `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_torusConjugationMap,
       `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_rootWeightMap,
       `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_root_weight,
       `VasiuICM.AffineGroupHopf.toBaseChange_injective_of_faithfullyFlat,
       `VasiuICM.HopfIdeal.BaseChangeDescent,
       `VasiuICM.SplitReductiveClosedSubgroupBaseChangeDescent,
       `VasiuICM.SplitReductiveClosedSubgroupBaseChangeDescent.ofHopfIdealBaseChangeDescent,
       `VasiuICM.AffineGroupHopfBaseChangeCoordinateInjective,
       `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_generated_of_closedSubgroupDescent,
       `VasiuICM.isReductive_baseChange_of_generated,
       `VasiuICM.isReductive_baseChange_of_closedSubgroupDescent,
       `VasiuICM.isReductive_baseChange_of_closedSubgroupDescent_faithfullyFlat,
       `VasiuICM.isReductive_baseChange_of_hopfIdealDescent_faithfullyFlat] do
    unless env.contains needed do
      throwError "focused split-reductive base-change regression: `{needed}` is missing"

/-! The torus-conjugation comparison must use the explicit three-factor
base-change comparison and the duplicate torus-factor base-change theorem. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some val :=
      (env.find?
        `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_torusConjugationMap).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused split-reductive base-change regression: torus-conjugation \
      comparison became opaque"
  let used := constsOf val
  unless used.contains `VasiuICM.baseChange_multiplyThreeMaps &&
      used.contains `VasiuICM.torusPolyTorusBaseChangeEquiv_eq_map_triple &&
      used.contains `VasiuICM.duplicateTorusFactor_baseChange &&
      used.contains `VasiuICM.AffineGroupHopf.multiplyThreeMaps_postcomp do
    throwError "focused split-reductive base-change regression: torus-conjugation \
      comparison must route through the explicit three-factor and duplicate-torus \
      base-change lemmas"

/-! The final root-weight theorem must be a consequence of the two transported
coordinate maps and the original split datum's root-weight field. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some val :=
      (env.find?
        `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_root_weight).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused split-reductive base-change regression: root-weight \
      transport became opaque"
  let used := constsOf val
  unless used.contains
        `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_torusConjugationMap &&
      used.contains
        `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_rootWeightMap &&
      used.contains `VasiuICM.AffineGroupHopf.SplitReductiveDatum.root_weight do
    throwError "focused split-reductive base-change regression: root-weight transport \
      must use the transported conjugation map, transported root-weight map, and \
      the original datum's root-weight proof"

/-! Split reductivity after base change must now require only generation, with
weight supplied by the repaired transport theorem. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some val :=
      (env.find? `VasiuICM.isReductive_baseChange_of_generated).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused split-reductive base-change regression: generated-only \
      reductivity theorem became opaque"
  let used := constsOf val
  unless used.contains
        `VasiuICM.isReductive_baseChange_of_weight_of_generated &&
      used.contains
        `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_root_weight do
    throwError "focused split-reductive base-change regression: generated-only \
      reductivity must discharge weight using the transported root-weight theorem"

/-! The new generation bridge may depend on actual closed-subgroup descent and
coordinate injectivity, but it must use the original datum's generation clause
after contracting the arbitrary closed subgroup of `G_S`. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some info :=
      env.find?
        `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_generated_of_closedSubgroupDescent
    | throwError "focused split-reductive base-change regression: generation descent \
      bridge is missing"
  let typeUsed := constsOf info.type
  unless typeUsed.contains
        `VasiuICM.SplitReductiveClosedSubgroupBaseChangeDescent &&
      typeUsed.contains `VasiuICM.AffineGroupHopfBaseChangeCoordinateInjective do
    throwError "focused split-reductive base-change regression: generation descent \
      bridge must expose closed-subgroup descent and coordinate injectivity"
  let some val := (info.value? (allowOpaque := true))
    | throwError "focused split-reductive base-change regression: generation descent \
      bridge became opaque"
  let used := constsOf val
  unless used.contains `VasiuICM.AffineGroupHopf.SplitReductiveDatum.generated &&
      used.contains
        `VasiuICM.SplitReductiveClosedSubgroupBaseChangeDescent.baseChange_contract &&
      used.contains `VasiuICM.HopfIdeal.one_tmul_mem_baseChangeIdeal do
    throwError "focused split-reductive base-change regression: generation descent \
      bridge must contract the closed subgroup, use the original generation clause, \
      and pass ideal membership through base change"

/-! The closed-subgroup-descent reductivity theorem must reduce to the
generated-only theorem through the generation bridge above. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some val :=
      (env.find? `VasiuICM.isReductive_baseChange_of_closedSubgroupDescent).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused split-reductive base-change regression: closed-subgroup \
      descent reductivity theorem became opaque"
  let used := constsOf val
  unless used.contains `VasiuICM.isReductive_baseChange_of_generated &&
      used.contains
        `VasiuICM.AffineGroupHopf.SplitReductiveDatum.baseChange_generated_of_closedSubgroupDescent do
    throwError "focused split-reductive base-change regression: closed-subgroup \
      descent reductivity must route through the generated-only theorem and the \
      generation descent bridge"

/-! Faithfully flat scalar extension should discharge the coordinate
injectivity side conditions, leaving only actual closed-subgroup descent. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some injVal :=
      (env.find? `VasiuICM.AffineGroupHopf.toBaseChange_injective_of_faithfullyFlat).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused split-reductive base-change regression: coordinate \
      injectivity lemma became opaque"
  unless (constsOf injVal).contains ``Module.FaithfullyFlat.tensorProduct_mk_injective do
    throwError "focused split-reductive base-change regression: coordinate injectivity \
      must be Mathlib faithful-flat tensor injectivity"

  let some ffVal :=
      (env.find?
        `VasiuICM.isReductive_baseChange_of_closedSubgroupDescent_faithfullyFlat).bind
          (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused split-reductive base-change regression: faithful-flat \
      reductivity theorem became opaque"
  let used := constsOf ffVal
  unless used.contains `VasiuICM.isReductive_baseChange_of_closedSubgroupDescent &&
      used.contains `VasiuICM.AffineGroupHopf.toBaseChange_injective_of_faithfullyFlat do
    throwError "focused split-reductive base-change regression: faithful-flat \
      reductivity must reduce to closed-subgroup descent and faithful-flat \
      coordinate injectivity"

/-! The sharpest public wrapper should expose Hopf-ideal extension/contraction
as the remaining descent boundary. -/
run_cmd liftTermElabM do
  let env <- getEnv
  let some adapterInfo :=
      env.find?
        `VasiuICM.SplitReductiveClosedSubgroupBaseChangeDescent.ofHopfIdealBaseChangeDescent
    | throwError "focused split-reductive base-change regression: Hopf-ideal \
      descent adapter is missing"
  let adapterTypeUsed := constsOf adapterInfo.type
  unless adapterTypeUsed.contains `VasiuICM.HopfIdeal.BaseChangeDescent &&
      adapterTypeUsed.contains `VasiuICM.SplitReductiveClosedSubgroupBaseChangeDescent do
    throwError "focused split-reductive base-change regression: Hopf-ideal descent \
      adapter must expose Hopf-ideal extension/contraction as closed-subgroup descent"

  let some val :=
      (env.find? `VasiuICM.isReductive_baseChange_of_hopfIdealDescent_faithfullyFlat).bind
        (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused split-reductive base-change regression: Hopf-ideal \
      descent reductivity theorem became opaque"
  let used := constsOf val
  unless used.contains
        `VasiuICM.isReductive_baseChange_of_closedSubgroupDescent_faithfullyFlat &&
      used.contains
        `VasiuICM.SplitReductiveClosedSubgroupBaseChangeDescent.ofHopfIdealBaseChangeDescent do
    throwError "focused split-reductive base-change regression: Hopf-ideal descent \
      reductivity must route through the closed-subgroup descent theorem"

end Moonenv.FocusedSplitReductiveBaseChange
