import RequestProject.Verified.SourceDerivedCompletedLocalUnconditional

/-!
# Audit guards for the discharged localization/invariants input

This module contains **no new mathematics**.  It fails to elaborate — and therefore fails
`lake build` — if the round that turned the localization/invariants input into a theorem
regresses.  Concretely it checks that

1. all declarations of the round are present;
2. the localized invariance theorem does **not** take the previously assumed package
   `VasiuICM.Conditional.LocalizationTameInvariantPackage` as a hypothesis, while its
   statement really is about `Algebra.IsInvariant` for the project's own
   `localizedAdjacentAction` on principal localizations;
3. the theorem carries no domain / non-zero-divisor hypothesis (it must not fall back on
   the earlier `IsDomain`-restricted result `isInvariant_localization`);
4. the package is proved from that theorem, and the unconditional completed-local
   endpoint has lost the package from its type while still going through the proved one;
5. the hypotheses are satisfiable (non-vacuity witness below);
6. none of these declarations depends on `sorryAx` or on any axiom beyond the three
   standard ones.
-/

open Lean Elab Command Meta

namespace VasiuICM.LocalizedTameInvariantGuards

open VasiuICM.Verified VasiuICM.Conditional

/-- Non-vacuity witness: the hypotheses of
`VasiuICM.Verified.isInvariant_localizedAdjacentAction` are satisfiable (here by the
trivial action of the trivial group on `ℤ` and `s = 2`), so the theorem is not vacuous. -/
example : True := by
  have _h := isInvariant_localizedAdjacentAction (1 : PUnit.{1} →* (ℤ ≃ₐ[ℤ] ℤ)) 2
    (by
      letI : MulSemiringAction PUnit.{1} ℤ :=
        MulSemiringAction.compHom _ (1 : PUnit.{1} →* (ℤ ≃ₐ[ℤ] ℤ))
      exact ⟨fun b _ => ⟨b, rfl⟩⟩)
  trivial

run_cmd liftTermElabM do
  let env ← getEnv
  let required : List Name :=
    [`VasiuICM.Verified.isInvariant_localizedAdjacentAction,
     `VasiuICM.Verified.localizationTameInvariantPackage,
     `VasiuICM.Verified.localization_fixedSubalgebra_equiv_unconditional,
     `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_unconditional]
  for declName in required do
    unless env.contains declName do
      throwError "localized-invariance regression: `{declName}` is missing"
  let typeUses (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "localized-invariance regression: `{declName}` is missing"
    unless info.type.getUsedConstants.contains needed do
      throwError "localized-invariance regression: the type of `{declName}` no longer \
        mentions `{needed}`"
  let typeAvoids (declName : Name) (forbidden : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "localized-invariance regression: `{declName}` is missing"
    if info.type.getUsedConstants.contains forbidden then
      throwError "localized-invariance regression: the type of `{declName}` has regained \
        `{forbidden}`"
  let valueUses (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "localized-invariance regression: `{declName}` is missing"
    let some val := (info.value? (allowOpaque := true))
      | throwError "localized-invariance regression: `{declName}` has no value"
    unless val.getUsedConstants.contains needed do
      throwError "localized-invariance regression: `{declName}` no longer goes through \
        `{needed}`"
  -- 2. the theorem is unconditional and is the intended statement
  typeAvoids `VasiuICM.Verified.isInvariant_localizedAdjacentAction
    `VasiuICM.Conditional.LocalizationTameInvariantPackage
  for needed in [`Algebra.IsInvariant, `VasiuICM.Conditional.localizedAdjacentAction,
      `Localization.Away, `Localization.awayMap, `MulSemiringAction.compHom] do
    typeUses `VasiuICM.Verified.isInvariant_localizedAdjacentAction needed
  -- 3. no domain or non-zero-divisor restriction, and no appeal to the restricted result
  for forbidden in [`IsDomain, `nonZeroDivisors, `IsFractionRing] do
    typeAvoids `VasiuICM.Verified.isInvariant_localizedAdjacentAction forbidden
  do
    let some info := env.find? `VasiuICM.Verified.isInvariant_localizedAdjacentAction
      | throwError "localized-invariance regression: the theorem is missing"
    let some val := (info.value? (allowOpaque := true))
      | throwError "localized-invariance regression: the theorem has no value"
    if val.getUsedConstants.contains `VasiuICM.Verified.isInvariant_localization then
      throwError "localized-invariance regression: the general theorem now depends on \
        the `IsDomain`-restricted result `isInvariant_localization`"
  -- 4. the package and the unconditional endpoint
  typeUses `VasiuICM.Verified.localizationTameInvariantPackage
    `VasiuICM.Conditional.LocalizationTameInvariantPackage
  valueUses `VasiuICM.Verified.localizationTameInvariantPackage
    `VasiuICM.Verified.isInvariant_localizedAdjacentAction
  for declName in [`VasiuICM.Verified.localization_fixedSubalgebra_equiv_unconditional,
      `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_unconditional] do
    typeAvoids declName `VasiuICM.Conditional.LocalizationTameInvariantPackage
    valueUses declName `VasiuICM.Verified.localizationTameInvariantPackage
  -- the completed-local endpoint still discloses its remaining isolated inputs
  for needed in [`VasiuICM.Conditional.StrictHenselianEtaleLocalTrivialityPackage,
      `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage] do
    typeUses `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_unconditional
      needed
  -- 6. no `sorryAx`, no nonstandard axioms
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for declName in required do
    let axioms ← collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "localized-invariance regression: `{declName}` depends on the \
          nonstandard assumption `{ax}`"

end VasiuICM.LocalizedTameInvariantGuards
