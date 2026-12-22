import RequestProject.Crystalline.FlatFppfLocalOnSource

/-!
# Hostile-audit guards for Stacks 02VL (M-CRYS 6K)

These guards add no mathematics.  They fail the build if the discipline of the
round is broken.

1. **Stacks 02VL is a theorem, not a hypothesis.**  The three split-locus
   theorems may not mention `FlatIsFppfLocalOnSource` in their types.  Since
   round 6L they may not mention
   `LocallyOfFinitePresentationIsFppfLocalOnSource` either.
2. **The proof is the intended one**: the scheme-theoretic statement goes
   through the stalkwise criterion and the algebraic descent lemma.
3. **No `sorry`, no nonstandard axioms** in the round-6K cone.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let checkType (n : Name) (words : List String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6K guard: the declaration {n} has disappeared"
    for w in words do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "6K guard: the type of {n} mentions `{w}`"
  for n in
      [``Va3.Dieudonne.Messing.contractedProductQuotients_of_split,
       ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split,
       ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_split] do
    checkType n ["FlatIsFppfLocalOnSource",
      "LocallyOfFinitePresentationIsFppfLocalOnSource"]

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6K guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "6K guard: {n} no longer uses {m}"
  usesConstant ``AlgebraicGeometry.Flat.of_comp_of_surjective
    ``RingHom.Flat.of_comp_of_faithfullyFlat
  usesConstant ``AlgebraicGeometry.Flat.of_comp_of_surjective
    ``AlgebraicGeometry.Flat.iff_flat_stalkMap
  usesConstant ``RingHom.Flat.of_comp_of_faithfullyFlat
    ``Module.Flat.of_faithfullyFlat_scalarTower
  usesConstant ``Va3.Dieudonne.Messing.flatIsFppfLocalOnSource
    ``AlgebraicGeometry.Flat.of_comp_of_surjective

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``Module.Flat.of_faithfullyFlat_scalarTower,
     ``RingHom.Flat.of_comp_of_faithfullyFlat,
     ``AlgebraicGeometry.Flat.of_comp_of_surjective,
     ``Va3.Dieudonne.Messing.flatIsFppfLocalOnSource,
     ``Va3.Dieudonne.Messing.contractedProductQuotients_of_split,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_split]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6K guard: `{declName}` depends on the nonstandard axiom `{ax}`"
