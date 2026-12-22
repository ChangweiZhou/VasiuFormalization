import RequestProject.Crystalline.FinitePresentationFppfLocalOnSource

/-!
# Hostile-audit guards for Stacks 02VM (M-CRYS 6N)

These guards add no mathematics.  They fail the build if the discipline of the
round is broken.

1. **The corrected packaging asks its caller for no scheme-level descent
   statement.**  The type of `ContractedProductQuotient.Inputs.of_towerDescent`
   may mention neither `FlatIsFppfLocalOnSource` (Stacks 02VL, a theorem since
   round 6K) nor `LocallyOfFinitePresentationIsFppfLocalOnSource` (Stacks 02VM).
2. **The residual boundary is pure commutative algebra.**  The statement of
   `FinitePresentationFaithfullyFlatTowerDescent` may mention no scheme, no vector
   group, no extension and no contracted product; and it must be what the geometric
   theorem consumes.
3. **The proof is the intended one**: the geometric theorem goes through the
   affine-chart criterion `HasRingHomProperty.iff_exists_appLE`, through openness of
   flat morphisms of finite presentation (`UniversallyOpen.of_flat`), and through the
   affine characterisation of faithful flatness
   (`Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine`).  In particular it may
   not silently become a restatement of the hypothesis.
4. **No `sorry`, no nonstandard axioms** in the round-6N cone.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let checkType (n : Name) (words : List String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6N guard: the declaration {n} has disappeared"
    for w in words do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "6N guard: the type of {n} mentions `{w}`"
  -- (1) the corrected packaging carries no scheme-level descent hypothesis
  checkType ``Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_towerDescent
    ["FlatIsFppfLocalOnSource", "LocallyOfFinitePresentationIsFppfLocalOnSource"]
  -- (2) the residual boundary mentions nothing geometric
  checkType ``Va3.Dieudonne.Messing.FinitePresentationFaithfullyFlatTowerDescent
    ["Scheme", "VectorGroup", "VectorExtension", "ContractedProduct", "AbelianScheme",
      "Messing"]
  -- the geometric theorem states no vector-extension notion either
  checkType ``AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent
    ["VectorGroup", "VectorExtension", "ContractedProduct", "AbelianScheme"]

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6N guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "6N guard: {n} no longer uses {m}"
  let target :=
    ``AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent
  -- (3) the intended ingredients
  usesConstant target ``AlgebraicGeometry.HasRingHomProperty.iff_exists_appLE
  usesConstant target ``AlgebraicGeometry.UniversallyOpen.of_flat
  usesConstant target ``AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine
  usesConstant target ``AlgebraicGeometry.arrowResLEAppIso
  usesConstant target ``AlgebraicGeometry.HasRingHomProperty.appLE
  -- and the residual algebra statement is what is consumed
  usesConstant target ``Va3.Dieudonne.Messing.FinitePresentationFaithfullyFlatTowerDescent
  usesConstant ``Va3.Dieudonne.Messing.locallyOfFinitePresentationIsFppfLocalOnSource_of_towerDescent
    target
  usesConstant ``Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_towerDescent
    ``Va3.Dieudonne.Messing.flatIsFppfLocalOnSource

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``Va3.Dieudonne.Messing.finitePresentation_of_bijective_tower,
     ``AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent,
     ``Va3.Dieudonne.Messing.locallyOfFinitePresentationIsFppfLocalOnSource_of_towerDescent,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_towerDescent]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6N guard: `{declName}` depends on the nonstandard axiom `{ax}`"
