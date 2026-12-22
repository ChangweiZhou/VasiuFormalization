import RequestProject.Crystalline.AbelianConstancyProperFieldBase
import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Hostile-audit guards for the field-base constancy round (M-CRYS 6I, field slice)

These guards add no mathematics.  They fail the build if the discipline of the
round is broken.

1. **The classical input really is gone.**  The type of
   `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_universallyClosed`
   may mention neither `StructureSheafConstancy` nor a global-sections
   hypothesis: its only hypotheses are integrality and universal closedness of
   the actual structure morphism.
2. **No forbidden inputs** in the dependency closure (blanket rigidity, the
   false global-freeness statement, the dual-abelian quarantine).
3. **The proofs are the intended ones.**  The global-sections isomorphism must
   really be obtained from Mathlib's
   `AlgebraicGeometry.isField_of_universallyClosed` through the section
   argument, and the constancy theorem must really go through the affine-base
   core lemma.
4. **Non-vacuity.**  A witness of the hypotheses must exist in the environment.
5. **No `sorry`, no nonstandard axioms** in the cone of the round.
-/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of this
project. -/
private partial def fieldBaseGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then fieldBaseGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => fieldBaseGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        fieldBaseGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (1): the classical geometric input is not a hypothesis any more.** -/

run_cmd do
  let env ← getEnv
  let checkType (n : Name) (words : List String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "field-base guard: the declaration {n} has disappeared"
    for w in words do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "field-base guard: the type of {n} mentions `{w}`"
  let forbiddenWords :=
    ["StructureSheafConstancy", "appTop", "AbelianToLocallyFreeVectorGroupHomZero",
     "VectorExtensionByGroup", "MessingVectorExtension",
     "LocallyFreeVectorGroupsAreFree", "VectorExtensionHomRigidityLocallyFree"]
  checkType ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_universallyClosed
    forbiddenWords

/-! **Guard (2): forbidden dependencies.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_universallyClosed,
     ``Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_universallyClosed,
     ``VasiuICM.CommGroupSchemeOver.isIso_appTop_of_universallyClosed]
  let closure := fieldBaseGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.VectorExtensionHomRigidityLocallyFree,
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree,
     ``Va3.Dieudonne.Messing.StructureSheafConstancy,
     ``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison]
  for n in forbidden do
    if closure.contains n then
      throwError "field-base guard: the field-base constancy cone depends on {n}"

/-! **Guard (3): the proofs are the intended ones.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "field-base guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "field-base guard: {n} no longer uses {m}"
  usesConstant ``AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_section
    ``AlgebraicGeometry.isField_of_universallyClosed
  usesConstant ``AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_section
    ``AlgebraicGeometry.Scheme.isIso_appTop_of_section_of_isField
  usesConstant ``VasiuICM.CommGroupSchemeOver.isIso_appTop_of_universallyClosed
    ``AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_section
  usesConstant ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_universallyClosed
    ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_isIso_appTop

/-! **Guard (4): non-vacuity.** -/

run_cmd do
  let env ← getEnv
  for n in [``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_trivial_over_field,
      ``VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field] do
    unless (env.find? n).isSome do
      throwError "field-base guard: the witness {n} has disappeared"

/-! **Guard (5): no `sorry`, no nonstandard axioms.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``AlgebraicGeometry.Scheme.isIso_appTop_of_section_of_isField,
     ``AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_section,
     ``VasiuICM.CommGroupSchemeOver.isIso_appTop_of_universallyClosed,
     ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_universallyClosed,
     ``Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_universallyClosed,
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_universallyClosed,
     ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability_over_field,
     ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_trivial_over_field,
     ``VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field,
     ``VasiuICM.AbelianSchemeCore.abelianToLocallyFreeVectorGroupHomZero_over_field,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field,
     ``Va3.Dieudonne.Messing.structureSheafConstancy_of_universallyClosed]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "field-base guard: `{declName}` depends on the nonstandard axiom `{ax}`"
