import RequestProject.Audit.EnvironmentGates
import RequestProject.Conditional.AE3RepresentedFamilyAmbientDescent
import RequestProject.Conditional.AE3RepresentedFamilyRestrictionKernels
import RequestProject.Conditional.AE3RepresentedFamilyClosedEmbedding
import RequestProject.Concrete.FamilyChartClosedEmbeddingNonVacuity
import RequestProject.Concrete.DedekindChartPatching
import RequestProject.Verified.BaseChangeAmbientMilnor
import RequestProject.Concrete.ProductChartPatching

/-!
# Focused gate for the represented `n`-chart descent

This gate pins the represented (`n`-chart) analogue of the two-chart
quotient-indexed descent:

* the four overlap compatibilities of the represented `n`-chart diagram;
* the descended Hopf algebra and affine group on its coordinate equalizer;
* the reduction of flatness of that equalizer to flatness of the chart
  coordinate algebras over their own quotient bases;
* the pairwise Milnor data at every ordered pair of charts;
* the ambient route which discharges the two chartwise Milnor obligations, the
  finite-type property and the comultiplication range condition.

It also checks that the derived constructions really route through the
theorems they are supposed to route through, rather than silently reusing a
stronger hypothesis.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedAE3FamilyRepresentedDescent

private def diag : Name :=
  `VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram

private def fam : Name := `VasiuICM.FamilyChartEqualizer

/-- Auxiliary declarations that the elaborator generates when it abstracts the
proof arguments of a definition (`foo._proof_3` and friends). -/
private def isAuxProofName (n : Name) : Bool :=
  n.isInternalDetail || (n.toString.splitOn "_proof_").length > 1

/-- The constants occurring in an expression, following the elaborator's
auxiliary proof declarations.  Proof arguments of a `def` are abstracted into
separate `_proof_i` constants, so a plain traversal of the definition body does
not see which theorems discharge its hypotheses. -/
private partial def constsOfWithAuxProofs (env : Environment) :
    List Expr → NameSet → NameSet
  | [], acc => acc
  | e :: rest, acc =>
    let (acc, extra) :=
      (constsOf e).toList.foldl (init := (acc, ([] : List Expr))) fun (acc, extra) n =>
        if acc.contains n then (acc, extra)
        else
          let acc := acc.insert n
          if isAuxProofName n then
            match (env.find? n).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true)) with
            | some v => (acc, v :: extra)
            | none => (acc, extra)
          else (acc, extra)
    constsOfWithAuxProofs env (extra ++ rest) acc

run_cmd liftTermElabM do
  let env ← getEnv
  for needed in
      [-- overlap compatibilities
       diag ++ `overlapCounit,
       diag ++ `overlapAntipode,
       diag ++ `overlapCounit_restrictLeft,
       diag ++ `overlapCounit_restrictRight,
       diag ++ `restrictLeft_chartAntipode,
       diag ++ `restrictRight_chartAntipode,
       -- descended structures
       diag ++ `familyDescendedHopfAlgebra,
       diag ++ `familyDescendedAffineGroup,
       diag ++ `familyDescendedAffineGroup_coord,
       -- flatness
       diag ++ `chartBaseChangeEquiv,
       diag ++ `chartBaseChange_flat,
       diag ++ `coordinateEqualizer_flat_of_chartFlat,
       diag ++ `familyDescendedAffineGroupOfChartFlat,
       -- pairwise Milnor data
       diag ++ `restrictLeft_baseChange_bijective,
       diag ++ `restrictRight_baseChange_bijective,
       diag ++ `ker_restrictLeftAlgHom,
       diag ++ `ker_restrictRightAlgHom,
       diag ++ `restrictLeftAlgHom_surjective,
       diag ++ `restrictRightAlgHom_surjective,
       diag ++ `ofRootCoverFamilyIdentifications,
       -- ambient route
       diag ++ `chartAlgebra_annihilates,
       diag ++ `AmbientData,
       diag ++ `evaluate_surjective_of_ambient,
       diag ++ `ker_evaluate_of_ambient,
       diag ++ `coordinateEqualizer_finiteType_of_ambient,
       diag ++ `coordinateEqualizer_isNoetherianRing_of_ambient,
       diag ++ `familyDescendedAffineGroupOfAmbient,
       diag ++ `comulInRange_of_ambientComul,
       diag ++ `familyDescendedAffineGroupOfAmbientComul,
       diag ++ `familyDescendedAffineGroupOfAmbientComulOfComaximal,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_pairwise_isCoprime,
       diag ++ `familyDescendedAffineGroupOfAmbientComulOfIdempotent,
       diag ++ `familyDescendedAffineGroupOfAmbientComulOfChain,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_binary,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_isIdempotentElem,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_chain,
       diag ++ `chartAlgebra_flat_of_flat,
       diag ++ `familyDescendedAffineGroupOfAmbientComulOfGlobalFlat,
       `VasiuICM.Module.Flat.of_surjective_algebraMap,
       `VasiuICM.Module.Flat.of_quotient_base,
       `VasiuICM.Module.flat_iff_flat_quotient_of_isIdempotentElem,
       -- general n-chart ambient theory
       fam ++ `AmbientMilnorData,
       fam ++ `AmbientMilnorData.chartMap_surjective,
       fam ++ `AmbientMilnorData.ambientMap,
       fam ++ `AmbientMilnorData.ambientMap_surjective,
       fam ++ `AmbientMilnorData.ker_ambientMap,
       fam ++ `AmbientMilnorData.evaluate_surjective,
       fam ++ `AmbientMilnorData.ker_evaluate,
       fam ++ `AmbientMilnorData.finiteType,
       fam ++ `AmbientMilnorData.isNoetherianRing,
       fam ++ `comulInRange_of_ambient_lift,
       fam ++ `comulInRange_of_ambientComul,
       -- componentwise closed embedding
       `VasiuICM.HopfIdeal.kerOfSurjectiveAlgHom,
       `VasiuICM.HopfIdeal.kerOfSurjectiveAlgHom_eq_kerOfSurjective,
       fam ++ `AmbientCounitCompatibility,
       fam ++ `AmbientAntipodeCompatibility,
       fam ++ `AmbientComulCompatibility,
       fam ++ `hopfCounit_ambientMap,
       fam ++ `hopfAntipode_ambientMap,
       fam ++ `hopfComul_ambientMap,
       fam ++ `ambientHopfIdeal,
       fam ++ `ambientQuotientEquiv,
       fam ++ `hopfCounit_ambientQuotientEquiv,
       fam ++ `hopfAntipode_ambientQuotientEquiv,
       fam ++ `hopfComul_ambientQuotientEquiv,
       fam ++ `milnorAmbientHopfIdeal,
       fam ++ `milnorAmbientQuotientEquiv,
       fam ++ `milnorDescendedClosedSubgroup,
       fam ++ `milnorDescendedClosedSubgroupCoordEquiv,
       diag ++ `familyAmbientHopfIdeal,
       diag ++ `familyAmbientQuotientEquiv,
       diag ++ `familyDescendedClosedSubgroup,
       diag ++ `familyDescendedClosedSubgroupCoordEquiv,
       -- non-vacuity of the closed embedding
       `VasiuICM.TautologicalChartDiagram.tautAmbientHopfIdeal,
       `VasiuICM.TautologicalChartDiagram.tautAmbientHopfIdeal_eq_bot,
       `VasiuICM.DisjointChartPatching.zmod30AmbientHopfIdeal_eq_bot,
       -- Dedekind chart bases
       `VasiuICM.Ideal.sup_inf_le_of_isDedekindDomain,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_isDedekindDomain,
       `VasiuICM.DedekindChartPatching.zAmbientHopfIdeal_eq_bot,
       -- the base-change ambient Milnor datum
       `VasiuICM.BaseChangeChartDiagram.lift,
       `VasiuICM.BaseChangeChartDiagram.baseChangeAmbientMilnorData,
       `VasiuICM.BaseChangeChartDiagram.baseChangeEqualizerEquiv,
       `VasiuICM.BaseChangeChartDiagram.dedekindBaseChangeAmbientMilnorData,
       -- local and product criteria for the distributivity law
       `VasiuICM.Ideal.sup_inf_le_of_localization_maximal,
       `VasiuICM.Ideal.sup_inf_le_of_preValuationRing_localization,
       `VasiuICM.Ideal.sup_inf_le_prod,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_localization_maximal,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_preValuationRing_localization,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_prod,
       `VasiuICM.FamilyIdealQuotientEqualizer.sup_inf_le_of_distributive_forall,
       `VasiuICM.FamilyIdealQuotientEqualizer.distributive_forall_iff_sup_inf_le,
       `VasiuICM.ProductChartPatching.prodChartIdeals_distributive,
       `VasiuICM.ProductChartPatching.prodAmbientHopfIdeal_eq_bot] do
    unless env.contains needed do
      throwError "focused represented n-chart descent regression: `{needed}` is missing"

/-! The chart-flatness affine group must go through the `n`-chart flatness
reduction, and not assume flatness of the equalizer outright. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (diag ++ `familyDescendedAffineGroupOfChartFlat)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented n-chart descent regression: construction opaque"
  let used := constsOf val
  unless used.contains (diag ++ `coordinateEqualizer_flat_of_chartFlat) do
    throwError "focused represented n-chart descent regression: the chart-flatness \
      affine group no longer goes through the n-chart flatness reduction"

/-! The flatness reduction itself must be Milnor patching for flat modules
applied to the represented chart base changes. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (diag ++ `coordinateEqualizer_flat_of_chartFlat)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented n-chart descent regression: reduction opaque"
  let used := constsOf val
  unless used.contains
      `VasiuICM.QuotientBaseGeometry.ComponentIdealFamily.flat_of_component_flat do
    throwError "focused represented n-chart descent regression: the equalizer \
      flatness reduction is no longer Milnor patching for flat modules"
  unless used.contains (diag ++ `chartBaseChange_flat) do
      throwError "focused represented n-chart descent regression: the chart inputs \
      are no longer the represented chart base changes"

/-! The source-shaped family constructor must assemble pairwise full-overlap
evidence internally from normalized roots, SGA 3 big cells and named
identifications. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let decl := diag ++ `ofRootCoverFamilyIdentifications
  let some info := env.find? decl
    | throwError "focused represented n-chart descent regression: source-shaped \
      family constructor missing"
  let typeUsed := constsOf info.type
  unless typeUsed.contains `VasiuICM.AE3NormalizedRootRecoveryData &&
      typeUsed.contains `VasiuICM.SGA3RepresentedBigCellData &&
      typeUsed.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellIdentifications do
    throwError "focused represented n-chart descent regression: source-shaped family \
      constructor must expose normalized roots, represented SGA 3 big cells, and \
      named full-overlap identifications"
  let some val := (info.value? (allowOpaque := true))
    | throwError "focused represented n-chart descent regression: source-shaped \
      family constructor became opaque"
  let used := constsOf val
  unless used.contains
        `VasiuICM.AE3RepresentedComponentPiClosure.FullBigCellEvidence.ofIdentifications &&
      used.contains (diag ++ `ofRootCoverFamily) do
    throwError "focused represented n-chart descent regression: source-shaped family \
      constructor must build full-overlap evidence internally before using the \
      represented family diagram constructor"

/-! The ambient affine group must discharge the two Milnor obligations from the
ambient datum and then reuse the chart-flatness construction. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (diag ++ `familyDescendedAffineGroupOfAmbient)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented n-chart descent regression: ambient \
      construction opaque"
  let used := constsOfWithAuxProofs env [val] {}
  unless used.contains (diag ++ `familyDescendedAffineGroupOfChartFlat) do
    throwError "focused represented n-chart descent regression: the ambient affine \
      group no longer reuses the chart-flatness construction"
  unless used.contains (fam ++ `AmbientMilnorData.evaluate_surjective) &&
      used.contains (fam ++ `AmbientMilnorData.ker_evaluate) &&
      used.contains (fam ++ `AmbientMilnorData.finiteType) do
    throwError "focused represented n-chart descent regression: the ambient affine \
      group no longer discharges the Milnor obligations from the ambient datum"

/-! Finite type of the `n`-chart equalizer must come from surjectivity of the
ambient coordinate map. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (fam ++ `AmbientMilnorData.finiteType)).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented n-chart descent regression: finite type opaque"
  let used := constsOf val
  unless used.contains `Algebra.FiniteType.of_surjective &&
      used.contains (fam ++ `AmbientMilnorData.ambientMap_surjective) do
    throwError "focused represented n-chart descent regression: finite type of the \
      n-chart equalizer no longer comes from the surjective ambient map"

/-! The componentwise closed embedding must really produce its Hopf ideal as
the kernel of the surjective ambient coordinate map, with surjectivity coming
from the ambient Milnor datum. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some valAmb := (env.find? (fam ++ `ambientHopfIdeal)).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented n-chart descent regression: closed embedding opaque"
  let usedAmb := constsOfWithAuxProofs env [valAmb] {}
  unless usedAmb.contains `VasiuICM.HopfIdeal.kerOfSurjectiveAlgHom do
    throwError "focused represented n-chart descent regression: the global closed \
      embedding no longer cuts out the kernel of the ambient coordinate map"
  unless usedAmb.contains (fam ++ `hopfCounit_ambientMap) &&
      usedAmb.contains (fam ++ `hopfComul_ambientMap) &&
      usedAmb.contains (fam ++ `hopfAntipode_ambientMap) do
    throwError "focused represented n-chart descent regression: the Hopf ideal \
      conditions are no longer the proved intertwining theorems"
  let some valMil := (env.find? (fam ++ `milnorAmbientHopfIdeal)).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused represented n-chart descent regression: Milnor route opaque"
  let usedMil := constsOfWithAuxProofs env [valMil] {}
  unless usedMil.contains (fam ++ `ambientHopfIdeal) &&
      usedMil.contains (fam ++ `AmbientMilnorData.ambientMap_surjective) do
    throwError "focused represented n-chart descent regression: the Milnor route to \
      the closed embedding no longer derives surjectivity from the ambient datum"

end Moonenv.FocusedAE3FamilyRepresentedDescent

#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.overlapCounit_restrictLeft
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.overlapCounit_restrictRight
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.restrictLeft_chartAntipode
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.restrictRight_chartAntipode

#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.familyDescendedHopfAlgebra
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.familyDescendedAffineGroup
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.coordinateEqualizer_flat_of_chartFlat
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.familyDescendedAffineGroupOfChartFlat

#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.ker_restrictLeftAlgHom
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.ker_restrictRightAlgHom

#print axioms VasiuICM.FamilyChartEqualizer.AmbientMilnorData.evaluate_surjective
#print axioms VasiuICM.FamilyChartEqualizer.AmbientMilnorData.ker_evaluate
#print axioms VasiuICM.FamilyChartEqualizer.AmbientMilnorData.finiteType
#print axioms VasiuICM.FamilyChartEqualizer.comulInRange_of_ambientComul
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.familyDescendedAffineGroupOfAmbientComul

#print axioms VasiuICM.HopfIdeal.kerOfSurjectiveAlgHom
#print axioms VasiuICM.FamilyChartEqualizer.hopfCounit_ambientMap
#print axioms VasiuICM.FamilyChartEqualizer.hopfComul_ambientMap
#print axioms VasiuICM.FamilyChartEqualizer.hopfAntipode_ambientMap
#print axioms VasiuICM.FamilyChartEqualizer.ambientHopfIdeal
#print axioms VasiuICM.FamilyChartEqualizer.ambientQuotientEquiv
#print axioms VasiuICM.FamilyChartEqualizer.milnorDescendedClosedSubgroup
#print axioms
  VasiuICM.AE3RepresentedComponentPiClosure.QuotientIndexedFamilyDiagram.familyDescendedClosedSubgroup
#print axioms VasiuICM.TautologicalChartDiagram.tautAmbientHopfIdeal_eq_bot
#print axioms VasiuICM.DisjointChartPatching.zmod30AmbientHopfIdeal_eq_bot

#print axioms VasiuICM.Ideal.sup_inf_le_of_isDedekindDomain
#print axioms VasiuICM.FamilyIdealQuotientEqualizer.distributive_of_isDedekindDomain
#print axioms VasiuICM.DedekindChartPatching.zAmbientHopfIdeal_eq_bot

#print axioms VasiuICM.BaseChangeChartDiagram.baseChangeAmbientMilnorData
#print axioms VasiuICM.BaseChangeChartDiagram.baseChangeEqualizerEquiv
#print axioms VasiuICM.BaseChangeChartDiagram.dedekindBaseChangeAmbientMilnorData

#print axioms VasiuICM.Ideal.sup_inf_le_of_localization_maximal
#print axioms VasiuICM.Ideal.sup_inf_le_of_preValuationRing_localization
#print axioms VasiuICM.Ideal.sup_inf_le_prod
#print axioms VasiuICM.FamilyIdealQuotientEqualizer.distributive_forall_iff_sup_inf_le
#print axioms VasiuICM.ProductChartPatching.prodAmbientHopfIdeal_eq_bot
