import RequestProject.Audit.EnvironmentGates
import RequestProject.Verified.BaseChangeChartHopf
import RequestProject.Concrete.BaseChangeHopfChartPatching

/-!
# Focused gate for the Hopf side of the base-change chart diagram

This gate pins the declarations that discharge the Hopf-side *inputs* of the
`n`-chart closed embedding for the base-change chart diagram of a flat Hopf
algebra:

* the transport of coalgebra / bialgebra / Hopf structures along an algebra
  equivalence;
* the chart Hopf structures on the base changes and the computation of the
  three chart operations on chart classes;
* the overlap counit and antipode with their two restriction compatibilities
  each;
* the three ambient compatibilities;
* effectivity of the descended comultiplication, the cut-out ambient Hopf
  ideal, its vanishing, and the three intertwining theorems;
* the Dedekind corollary and the concrete `𝔾ₘ`-over-`ℤ` instance.

It also checks structurally that the derived constructions really route through
the theorems they are supposed to route through.
-/

open Lean Elab Command Meta Moonenv

namespace Moonenv.FocusedBaseChangeHopfDescent

private def bc : Name := `VasiuICM.BaseChangeChartDiagram

private def tr : Name := `VasiuICM.HopfTransport

private def fam : Name := `VasiuICM.FamilyChartEqualizer

/-- Auxiliary declarations that the elaborator generates when it abstracts the
proof arguments of a definition (`foo._proof_3` and friends). -/
private def isAuxProofName (n : Name) : Bool :=
  n.isInternalDetail || (n.toString.splitOn "_proof_").length > 1

/-- The constants occurring in an expression, following the elaborator's
auxiliary proof declarations. -/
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
      [-- transport of Hopf structures along an algebra equivalence
       tr ++ `transportComul,
       tr ++ `transportCounit,
       tr ++ `transportAntipode,
       tr ++ `transportCoalgebra,
       tr ++ `transportBialgebra,
       tr ++ `transportHopfAlgebra,
       tr ++ `counit_transportHopfAlgebra,
       tr ++ `comul_transportHopfAlgebra,
       tr ++ `antipode_transportHopfAlgebra,
       -- chart Hopf structures on the base changes
       bc ++ `chartAlgebra,
       bc ++ `chartTower,
       bc ++ `chartTensorEquiv,
       bc ++ `chartHopfAlgebra,
       bc ++ `chart_counit_mk,
       bc ++ `chart_antipode_mk,
       -- overlap compatibilities
       bc ++ `overlapCounit,
       bc ++ `overlapCounit_left,
       bc ++ `overlapCounit_right,
       bc ++ `overlapAntipode,
       bc ++ `overlapAntipode_left,
       bc ++ `overlapAntipode_right,
       -- the three ambient compatibilities
       bc ++ `ambientCounitCompatibility,
       bc ++ `ambientAntipodeCompatibility,
       bc ++ `ambientComulCompatibility,
       -- descent
       bc ++ `equalizerFlat,
       bc ++ `baseChangeComulInRange,
       bc ++ `baseChangeComulEffectivity,
       bc ++ `baseChangeAmbientHopfIdeal,
       bc ++ `baseChangeAmbientHopfIdeal_eq_bot,
       bc ++ `hopfCounit_baseChangeEqualizerEquiv,
       bc ++ `hopfAntipode_baseChangeEqualizerEquiv,
       bc ++ `hopfComul_baseChangeEqualizerEquiv,
       -- the descended closed subgroup
       bc ++ `baseChangeDescendedClosedSubgroup,
       bc ++ `baseChangeDescendedClosedSubgroup_eq_whole,
       bc ++ `baseChangeDescendedCoordEquiv,
       -- Dedekind corollary and concrete instance
       bc ++ `dedekindBaseChangeAmbientHopfIdeal,
       bc ++ `dedekindBaseChangeAmbientHopfIdeal_eq_bot,
       `VasiuICM.BaseChangeHopfChartPatching.gmAmbientHopfIdeal,
       `VasiuICM.BaseChangeHopfChartPatching.gmAmbientHopfIdeal_eq_bot] do
    unless env.contains needed do
      throwError "focused base-change Hopf descent regression: `{needed}` is missing"

/-! The chart Hopf structures must be transported along the base-change
isomorphism, and not assumed. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (bc ++ `chartHopfAlgebra)).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused base-change Hopf descent regression: construction opaque"
  let used := constsOfWithAuxProofs env [val] {}
  unless used.contains (tr ++ `transportHopfAlgebra) do
    throwError "focused base-change Hopf descent regression: the chart Hopf \
      structures are no longer transported along the base-change isomorphism"
  unless used.contains (bc ++ `chartTensorEquiv) do
    throwError "focused base-change Hopf descent regression: the transport no \
      longer uses the canonical base-change isomorphism"

/-! Effectivity of the descended comultiplication must come from the Milnor
route together with the ambient comultiplication, and not be assumed. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (bc ++ `baseChangeComulEffectivity)).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused base-change Hopf descent regression: effectivity opaque"
  let used := constsOfWithAuxProofs env [val] {}
  unless used.contains `VasiuICM.FamilyChartEqualizer.comulEffectivity_of_inRange_of_milnor do
    throwError "focused base-change Hopf descent regression: effectivity no longer \
      goes through the Milnor route"
  unless used.contains (bc ++ `baseChangeComulInRange) do
    throwError "focused base-change Hopf descent regression: the range condition is \
      no longer discharged by the ambient comultiplication"

/-! The cut-out Hopf ideal must be the one produced by the `n`-chart Milnor
closed-embedding theorem, fed by the three ambient compatibilities. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? (bc ++ `baseChangeAmbientHopfIdeal)).bind (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused base-change Hopf descent regression: Hopf ideal opaque"
  let used := constsOfWithAuxProofs env [val] {}
  unless used.contains (fam ++ `milnorAmbientHopfIdeal) do
    throwError "focused base-change Hopf descent regression: the Hopf ideal no longer \
      routes through the n-chart Milnor closed embedding"
  for compat in
      [bc ++ `ambientCounitCompatibility,
       bc ++ `ambientAntipodeCompatibility,
       bc ++ `ambientComulCompatibility] do
    unless used.contains compat do
      throwError "focused base-change Hopf descent regression: `{compat}` is no longer \
        an input of the cut-out Hopf ideal"

/-! The concrete `𝔾ₘ`-over-`ℤ` instance must be an instance of the general
Dedekind statement, and not a separate ad hoc computation. -/
run_cmd liftTermElabM do
  let env ← getEnv
  let some val := (env.find? `VasiuICM.BaseChangeHopfChartPatching.gmAmbientHopfIdeal_eq_bot).bind
      (fun c => (ConstantInfo.value? (allowOpaque := true)) c (allowOpaque := true))
    | throwError "focused base-change Hopf descent regression: concrete instance opaque"
  let used := constsOfWithAuxProofs env [val] {}
  unless used.contains (bc ++ `dedekindBaseChangeAmbientHopfIdeal_eq_bot) do
    throwError "focused base-change Hopf descent regression: the concrete instance no \
      longer instantiates the Dedekind statement"

end Moonenv.FocusedBaseChangeHopfDescent
