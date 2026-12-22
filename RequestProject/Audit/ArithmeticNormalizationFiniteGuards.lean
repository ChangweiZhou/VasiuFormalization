import RequestProject.Conditional.ArithmeticSchemeNormalizationFinite

/-!
# Audit guards for the *proved* arithmetic finiteness of the normalization

This module contains **no mathematics**.  It fails to elaborate — and therefore fails
`lake build` — if the arithmetic finiteness results of

* `RequestProject/Concrete/ArithmeticNormalizationFinite.lean` and
* `RequestProject/Conditional/ArithmeticSchemeNormalizationFinite.lean`

regress to a boundary.  Concretely it checks that

1. the core ring theorem is present and is really Mathlib's `IsIntegralClosure.finite`
   (no postulated module finiteness);
2. the scheme-level arithmetic theorems really conclude
   `VasiuICM.SchemeNormalization.FiniteNormalizationTheorem`, i.e. the clause
   `[Va3, proof of Prop. 3.4.1]` is *proved*, not assumed, on those pathways;
3. the local-to-global passage really uses Mathlib's `AlgebraicGeometry.IsFinite`
   together with its locality (`HasAffineProperty`), so no second scheme-level
   finiteness boundary is introduced;
4. none of these results depends on `sorryAx` or on any axiom beyond `propext`,
   `Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command Meta

namespace VasiuICM.ArithmeticNormalizationFiniteGuards

run_cmd liftTermElabM do
  let env ← getEnv
  -- 1. the core ring theorem is Mathlib's `IsIntegralClosure.finite`
  match env.find?
      `VasiuICM.ArithmeticNormalization.moduleFinite_ringNormalizationIn_of_isIntegrallyClosed with
  | none => throwError "arithmetic finiteness regression: the core ring theorem \
      `moduleFinite_ringNormalizationIn_of_isIntegrallyClosed` is missing"
  | some info =>
    let some val := (info.value? (allowOpaque := true))
      | throwError "arithmetic finiteness regression: the core ring theorem has no proof"
    unless val.getUsedConstants.contains `IsIntegralClosure.finite do
      throwError "arithmetic finiteness regression: the core ring theorem no longer uses \
        Mathlib's `IsIntegralClosure.finite`; module finiteness must never be postulated"
  -- 2. the scheme-level arithmetic theorems really prove the source clause
  for needed in
      [`VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_of_charts,
       `VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_dedekind,
       `VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_localization,
       `VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_numberField_localization,
       `VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_of_isIntegral_dedekind,
       `VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_normal,
       `VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_polynomial,
       `VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_baseChange] do
    match env.find? needed with
    | none => throwError "arithmetic finiteness regression: `{needed}` is missing"
    | some info =>
      unless info.type.getUsedConstants.contains
          `VasiuICM.SchemeNormalization.FiniteNormalizationTheorem do
        throwError "arithmetic finiteness regression: `{needed}` no longer concludes the \
          actual source clause `FiniteNormalizationTheorem`"
  -- 3. the local-to-global passage is an actual one
  match env.find? `VasiuICM.ArithmeticSchemeNormalization.isFinite_of_iSup_eq_top with
  | none => throwError "arithmetic finiteness regression: the local-to-global theorem \
      `isFinite_of_iSup_eq_top` is missing"
  | some info =>
    unless info.type.getUsedConstants.contains `AlgebraicGeometry.IsFinite do
      throwError "arithmetic finiteness regression: the local-to-global theorem no longer \
        concludes Mathlib's actual `AlgebraicGeometry.IsFinite`"
    let some val := (info.value? (allowOpaque := true))
      | throwError "arithmetic finiteness regression: the local-to-global theorem has no proof"
    unless val.getUsedConstants.contains `AlgebraicGeometry.HasAffineProperty.of_iSup_eq_top do
      throwError "arithmetic finiteness regression: the local-to-global theorem no longer uses \
        Mathlib's locality of `IsFinite`; the passage from charts to schemes must stay actual"
  -- 4. no `sorryAx`, no exotic axioms
  for needed in
      [`VasiuICM.ArithmeticNormalization.moduleFinite_ringNormalizationIn_of_isIntegral_base,
       `VasiuICM.ArithmeticNormalization.moduleFinite_ringNormalizationIn_localization,
       `VasiuICM.ArithmeticSchemeNormalization.nu_app_finite_of_moduleFinite,
       `VasiuICM.ArithmeticSchemeNormalization.nu_isFinite_of_charts,
       `VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_of_charts,
       `VasiuICM.ArithmeticSchemeNormalization.finiteNormalizationTheorem_baseChange] do
    let axs ← Lean.collectAxioms needed
    for a in axs do
      unless a == `propext || a == `Classical.choice || a == `Quot.sound do
        throwError "arithmetic finiteness regression: `{needed}` depends on the axiom `{a}`"
  logInfo "arithmetic finiteness guard: finiteness of the normalization morphism is an actual \
    theorem on the Vasiu arithmetic pathway — the ring engine is Mathlib's \
    `IsIntegralClosure.finite`, the chart-to-scheme passage is Mathlib's locality of \
    `AlgebraicGeometry.IsFinite`, and no result depends on `sorryAx`"

end VasiuICM.ArithmeticNormalizationFiniteGuards
