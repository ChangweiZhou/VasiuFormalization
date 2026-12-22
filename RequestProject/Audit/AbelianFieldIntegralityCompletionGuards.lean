import RequestProject.Crystalline.AbelianConstancyProperFieldBase

/-!
# Hostile-audit guards for the field-base integrality completion (M-CRYS 6R)

These guards add no mathematics.  They fail the build if the discipline of the
round is broken.  See `ABELIAN_FIELD_INTEGRALITY_COMPLETION_AUDIT.md`.

1. **Integrality really is gone from the caller-facing statements.**  The types
   of the five public declarations of the round may mention none of
   `IsIntegral`, `IrreducibleSpace`, `IsDomain`, `ContractedProductQuotients`,
   `StructureSheafConstancy`, nor any of the forbidden stand-in names
   (`AbelianSchemeTotalSpaceIntegral`, `SmoothConnectedImpliesIntegral`,
   `GeometricallyIntegralAbelianFibres`).
2. **The forbidden stand-in names do not exist in the environment at all.**
3. **The proof really is the Route-B `H⁰` argument.**  The unconditional
   `Γ(A, O_A) = K` theorem must use the connected/reduced global-sections
   theorem and must *not* use `AlgebraicGeometry.isField_of_universallyClosed`,
   which is the integrality-based route of round 6M.
4. **The false shortcut is not used.**  Nothing in the cone of the round may
   derive `AlgebraicGeometry.IsIntegral` of the total space — in particular the
   mathematically false implication "connected + reduced ⇒ irreducible" cannot
   have crept in, since `IrreducibleSpace` never appears.
5. **No `sorry`, no nonstandard axioms** in the cone of the round.
-/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of this
project. -/
private partial def sixRGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then sixRGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => sixRGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        sixRGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (1): no integrality (or stand-in) in the caller-facing types.** -/

run_cmd do
  let env ← getEnv
  let forbiddenWords :=
    ["IsIntegral", "IrreducibleSpace", "IsDomain", "ContractedProductQuotients",
     "StructureSheafConstancy", "AbelianSchemeTotalSpaceIntegral",
     "SmoothConnectedImpliesIntegral", "GeometricallyIntegralAbelianFibres"]
  let publicDecls : List Name :=
    [``VasiuICM.AbelianSchemeCore.isIso_appTop,
     ``VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field,
     ``VasiuICM.AbelianSchemeCore.abelianToLocallyFreeVectorGroupHomZero_over_field,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field]
  for n in publicDecls do
    let some ci := env.find? n
      | throwError "6R guard: the declaration {n} has disappeared"
    for w in forbiddenWords do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "6R guard: the type of {n} mentions `{w}`"

/-! **Guard (2): the forbidden stand-in names do not exist.** -/

run_cmd do
  let env ← getEnv
  let banned : List Name :=
    [`VasiuICM.AbelianSchemeTotalSpaceIntegral,
     `VasiuICM.SmoothConnectedImpliesIntegral,
     `VasiuICM.GeometricallyIntegralAbelianFibres,
     `Va3.Dieudonne.Messing.AbelianSchemeTotalSpaceIntegral,
     `Va3.Dieudonne.Messing.SmoothConnectedImpliesIntegral,
     `Va3.Dieudonne.Messing.GeometricallyIntegralAbelianFibres]
  for n in banned do
    if (env.find? n).isSome then
      throwError "6R guard: the forbidden integrality stand-in `{n}` was introduced"

/-! **Guard (3): the proof is the Route-B `H⁰` argument.** -/

run_cmd do
  let env ← getEnv
  let usedConstants (n : Name) : CommandElabM (Array Name) := do
    let some ci := env.find? n
      | throwError "6R guard: the declaration {n} has disappeared"
    return ci.type.getUsedConstants ++
      (match (ci.value? (allowOpaque := true)) with
        | some v => v.getUsedConstants
        | none => #[])
  let used ← usedConstants ``VasiuICM.AbelianSchemeCore.isIso_appTop
  for m in [``VasiuICM.FieldGlobalSections.isField_globalSections_of_universallyClosed,
      ``AlgebraicGeometry.Scheme.isIso_appTop_of_section_of_isField] do
    unless used.contains m do
      throwError "6R guard: VasiuICM.AbelianSchemeCore.isIso_appTop no longer uses {m}"
  if used.contains ``AlgebraicGeometry.isField_of_universallyClosed then
    throwError "6R guard: the unconditional Γ(A,O_A)=K theorem fell back on the \
      integrality-based `AlgebraicGeometry.isField_of_universallyClosed`"
  -- the derived instances must come from the actual fields of `AbelianSchemeCore`
  let usedRed ← usedConstants ``VasiuICM.AbelianSchemeCore.isReduced_carrier
  unless usedRed.contains ``VasiuICM.SmoothReduced.isReduced_of_smooth_over_field do
    throwError "6R guard: reducedness of the total space is no longer derived from smoothness"
  let usedConn ← usedConstants ``VasiuICM.AbelianSchemeCore.connectedSpace_carrier
  unless usedConn.contains
      ``VasiuICM.FieldGlobalSections.connectedSpace_of_connected_geometric_fibre do
    throwError "6R guard: connectedness of the total space is no longer derived from the \
      geometrically connected fibres"

/-! **Guard (4): the false shortcut "connected + reduced ⇒ irreducible" is absent.**

`AlgebraicGeometry.IsIntegral` is by definition `IrreducibleSpace` + `IsReduced`.
No declaration in the project cone of this round may mention it, so in particular
nobody can have manufactured irreducibility out of connectedness. -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``VasiuICM.AbelianSchemeCore.isIso_appTop,
     ``VasiuICM.AbelianSchemeCore.isReduced_carrier,
     ``VasiuICM.AbelianSchemeCore.connectedSpace_carrier,
     ``VasiuICM.FieldGlobalSections.isField_globalSections_of_universallyClosed,
     ``VasiuICM.FieldGlobalSections.eq_zero_or_one_of_isIdempotentElem,
     ``VasiuICM.SmoothReduced.isReduced_of_smooth_over_field]
  let closure := sixRGuardClosure env roots {}
  for n in closure.toList do
    let some ci := env.find? n | continue
    let deps :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    if deps.contains ``AlgebraicGeometry.IsIntegral then
      throwError "6R guard: `{n}`, in the cone of the unconditional field-base theorems, \
        mentions `AlgebraicGeometry.IsIntegral`; the round must not reintroduce integrality"
    if deps.contains ``IrreducibleSpace then
      throwError "6R guard: `{n}`, in the cone of the unconditional field-base theorems, \
        mentions `IrreducibleSpace`; note that connected + reduced does NOT imply irreducible"

/-! **Guard (5): no `sorry`, no nonstandard axioms.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``VasiuICM.SmoothReduced.isReduced_of_smooth,
     ``VasiuICM.SmoothReduced.isReduced_of_smooth_over_field,
     ``VasiuICM.FieldGlobalSections.isField_of_isIntegral_of_trivialIdempotents,
     ``VasiuICM.FieldGlobalSections.nontrivial_globalSections,
     ``VasiuICM.FieldGlobalSections.eq_zero_or_one_of_isIdempotentElem,
     ``VasiuICM.FieldGlobalSections.isField_globalSections_of_universallyClosed,
     ``VasiuICM.FieldGlobalSections.connectedSpace_of_connected_geometric_fibre,
     ``VasiuICM.AbelianSchemeCore.isReduced_carrier,
     ``VasiuICM.AbelianSchemeCore.connectedSpace_carrier,
     ``VasiuICM.AbelianSchemeCore.isIso_appTop,
     ``VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field,
     ``VasiuICM.AbelianSchemeCore.abelianToLocallyFreeVectorGroupHomZero_over_field,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6R guard: `{declName}` depends on the nonstandard axiom `{ax}`"
