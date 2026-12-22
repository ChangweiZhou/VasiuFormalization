import RequestProject.Crystalline.AbelianConstancyStructureSheaf
import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Hostile-audit guards for the constancy round (M-CRYS 6I)

These guards add no mathematics.  They fail the build if the discipline of round
M-CRYS 6I is broken.

1. **The hypothesis is not conclusion-equivalent.**  The type of
   `StructureSheafConstancy` may mention neither the constancy statement it is
   used to prove, nor `Hom(A, V) = 0`, nor any extension, pushout or `Ext`
   vocabulary: it speaks only of the structure morphism and of sections of the
   structure sheaves.
2. **No forbidden inputs.**  The dependency closure of the round-6I theorems may
   not contain the round-6D blanket rigidity, the false global-freeness
   statement, the dual-abelian quarantine, or the two geometric inputs
   `ProperConstancyIntoVectorGroups` / `AbelianToLocallyFreeVectorGroupHomZero`
   as *hypotheses* — they are now conclusions.
3. **The proofs are the intended ones.**  The general-base theorem must really
   go through the affine-base core lemma
   `AlgebraicGeometry.Scheme.eq_comp_of_isIso_appTop` and through the
   affineness of vector groups over the base.
4. **Non-vacuity.**  A witness of `StructureSheafConstancy` must exist in the
   environment.
5. **No `sorry`, no nonstandard axioms** in the round-6I cone.
-/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of this
project. -/
private partial def sixIGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then sixIGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => sixIGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        sixIGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (1): the hypothesis is not conclusion-equivalent.** -/

run_cmd do
  let env ← getEnv
  let checkType (n : Name) (words : List String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6I guard: the declaration {n} has disappeared"
    for w in words do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "6I guard: the type of {n} mentions `{w}`"
  let forbiddenWords :=
    ["ProperConstancyIntoVectorGroups", "AbelianToLocallyFreeVectorGroupHomZero",
     "VectorExtensionByGroup", "MessingVectorExtension", "IsExtensionPushoutLF",
     "ExtVecRepresentationLocallyFree", "LocallyFreeVectorGroupsAreFree",
     "VectorExtensionHomRigidityLocallyFree"]
  checkType ``Va3.Dieudonne.Messing.StructureSheafConstancy forbiddenWords

/-! **Guard (2): forbidden dependencies.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_structureSheafConstancy,
     ``Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_structureSheafConstancy,
     ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_isIso_appTop,
     ``VasiuICM.IsVectorGroupLocally.isAffineHom]
  let closure := sixIGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.VectorExtensionHomRigidityLocallyFree,
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree,
     ``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "6I guard: the constancy cone depends on {n}"

/-! **Guard (3): the proofs are the intended ones.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6I guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "6I guard: {n} no longer uses {m}"
  usesConstant ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_structureSheafConstancy
    ``AlgebraicGeometry.Scheme.eq_comp_of_isIso_appTop
  usesConstant ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_structureSheafConstancy
    ``VasiuICM.IsVectorGroupLocally.isAffineHom
  usesConstant ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_isIso_appTop
    ``AlgebraicGeometry.Scheme.eq_comp_of_isIso_appTop

/-! **Guard (4): non-vacuity.** -/

run_cmd do
  let env ← getEnv
  for n in [``Va3.Dieudonne.Messing.structureSheafConstancy_zeroVectorGroup,
      ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_zeroVectorGroup] do
    unless (env.find? n).isSome do
      throwError "6I guard: the non-vacuity witness {n} has disappeared"

/-! **Guard (5): no `sorry`, no nonstandard axioms.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``AlgebraicGeometry.Scheme.eq_comp_of_isIso_appTop,
     ``VasiuICM.IsVectorGroup.isAffineHom,
     ``VasiuICM.IsVectorGroupLocally.isAffineHom,
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isAffine_carrier,
     ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_isIso_appTop,
     ``Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop,
     ``Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_structureSheafConstancy,
     ``Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_structureSheafConstancy,
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_structureSheafConstancy,
     ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability_of_structureSheafConstancy,
     ``Va3.Dieudonne.Messing.isIso_appTop_of_structureSheafConstancy,
     ``Va3.Dieudonne.Messing.structureSheafConstancy_zeroVectorGroup]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6I guard: `{declName}` depends on the nonstandard axiom `{ax}`"
