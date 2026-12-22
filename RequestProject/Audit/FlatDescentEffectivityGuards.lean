import RequestProject.Crystalline.AffineEffectiveDescent

/-!
# Audit guards for effective flat descent

This module contains **no new mathematics**.  It fails to elaborate — and hence
fails `lake build` — if the effective-descent round regresses.  Concretely it
checks that

1. all declarations of the round are present;
2. the descent theorems are **generic**: neither their types nor their
   project-internal dependency closures mention any of the vector-extension /
   contracted-product / abelian-scheme vocabulary, so they cannot be a
   special-purpose restatement of the geometric problem they are meant to
   solve;
3. effectivity uses only `Module.Flat`, not `Module.FaithfullyFlat`, and the
   descended object is the actual equalizer subalgebra (not an existential);
4. the geometric corollary really produces an actual scheme with an actual
   base-change isomorphism, and goes through the algebra theorem;
5. the notions are non-vacuous (the cofree data are in the environment);
6. none of these declarations depends on `sorryAx` or on any axiom beyond the
   three standard ones.
-/

open Lean Elab Command

namespace VasiuICM.FlatDescentEffectivityGuards

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def descentGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then descentGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => descentGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        descentGuardClosure env (keep.toList ++ rest) seen

/-- The declarations this round must keep. -/
private def roundDecls : List Name :=
  [``VasiuICM.FlatDescent.DescentDatum,
   ``VasiuICM.FlatDescent.DescentDatum.desc,
   ``VasiuICM.FlatDescent.DescentDatum.compare,
   ``VasiuICM.FlatDescent.DescentDatum.equiv,
   ``VasiuICM.FlatDescent.AlgebraDescentDatum,
   ``VasiuICM.FlatDescent.AlgebraDescentDatum.descAlg,
   ``VasiuICM.FlatDescent.AlgebraDescentDatum.algEquiv,
   ``VasiuICM.FlatDescent.descAlgHom,
   ``VasiuICM.FlatDescent.descAlgHom_naturality,
   ``VasiuICM.FlatDescent.coverHom,
   ``VasiuICM.FlatDescent.AlgebraDescentDatum.descendedScheme,
   ``VasiuICM.FlatDescent.AlgebraDescentDatum.descendedHom,
   ``VasiuICM.FlatDescent.AlgebraDescentDatum.baseChangeIso,
   ``VasiuICM.FlatDescent.AlgebraDescentDatum.baseChangeIso_inv_fst,
   ``VasiuICM.FlatDescent.cofree,
   ``VasiuICM.FlatDescent.cofreeAlg]

/-! **Guard (1): everything is still there.** -/

run_cmd do
  let env ← getEnv
  for n in roundDecls do
    unless (env.find? n).isSome do
      throwError "flat-descent guard: the declaration {n} has disappeared"

/-! **Guard (2): the descent theorems are generic.**

Neither the statements nor their project-internal dependency closures may
mention the geometric objects the round is ultimately about. -/

run_cmd do
  let env ← getEnv
  let forbiddenWords : List String :=
    ["MessingVectorExtension", "VectorExtensionByGroup", "ContractedProductQuotient",
     "AbelianScheme", "UniversalVectorExtension", "LocallyFreeVectorGroup",
     "SplitVectorExtensions", "FinitePresentationFaithfullyFlatTowerDescent",
     "LocallyOfFinitePresentationIsFppfLocalOnSource", "LocallyFreeVectorGroupsAreFree"]
  for n in roundDecls do
    let some ci := env.find? n
      | throwError "flat-descent guard: the declaration {n} has disappeared"
    for w in forbiddenWords do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "flat-descent guard: the type of {n} mentions `{w}`, so it is no \
          longer a generic descent statement"
  let cone := descentGuardClosure env roundDecls {}
  for m in cone.toList do
    for w in forbiddenWords do
      if ((toString m).splitOn w).length > 1 then
        throwError "flat-descent guard: the dependency closure of the descent round \
          contains `{m}`, which mentions `{w}`"

/-! **Guard (3): effectivity needs only flatness, and the descended object is
the actual equalizer.** -/

run_cmd do
  let env ← getEnv
  let typeUses (n needed : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "flat-descent guard: the declaration {n} has disappeared"
    unless ci.type.getUsedConstants.contains needed do
      throwError "flat-descent guard: the type of {n} no longer mentions `{needed}`"
  let typeAvoids (n forbidden : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "flat-descent guard: the declaration {n} has disappeared"
    if ci.type.getUsedConstants.contains forbidden then
      throwError "flat-descent guard: the type of {n} has acquired `{forbidden}`"
  typeUses ``VasiuICM.FlatDescent.DescentDatum.equiv ``Module.Flat
  typeAvoids ``VasiuICM.FlatDescent.DescentDatum.equiv ``Module.FaithfullyFlat
  typeUses ``VasiuICM.FlatDescent.AlgebraDescentDatum.algEquiv ``Module.Flat
  typeAvoids ``VasiuICM.FlatDescent.AlgebraDescentDatum.algEquiv ``Module.FaithfullyFlat
  -- the descended module is a genuine submodule of `N`, defined as a kernel
  typeUses ``VasiuICM.FlatDescent.DescentDatum.desc ``Submodule
  do
    let some ci := env.find? ``VasiuICM.FlatDescent.DescentDatum.desc
      | throwError "flat-descent guard: `desc` has disappeared"
    let some v := (ci.value? (allowOpaque := true))
      | throwError "flat-descent guard: `desc` has no value"
    unless v.getUsedConstants.contains ``LinearMap.ker do
      throwError "flat-descent guard: the descended module is no longer the actual \
        equalizer (`LinearMap.ker` has left its definition)"
  typeUses ``VasiuICM.FlatDescent.AlgebraDescentDatum.descAlg ``Subalgebra
  -- effectivity is an isomorphism, not an existential
  typeUses ``VasiuICM.FlatDescent.DescentDatum.equiv ``LinearEquiv
  typeUses ``VasiuICM.FlatDescent.AlgebraDescentDatum.algEquiv ``AlgEquiv

/-! **Guard (4): the geometric corollary is about actual schemes and goes
through the algebra theorem.** -/

run_cmd do
  let env ← getEnv
  let valueUses (n needed : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "flat-descent guard: the declaration {n} has disappeared"
    let some v := (ci.value? (allowOpaque := true))
      | throwError "flat-descent guard: {n} has no value"
    unless v.getUsedConstants.contains needed do
      throwError "flat-descent guard: {n} no longer goes through `{needed}`"
  valueUses ``VasiuICM.FlatDescent.AlgebraDescentDatum.algEquiv
    ``VasiuICM.FlatDescent.DescentDatum.equiv
  valueUses ``VasiuICM.FlatDescent.AlgebraDescentDatum.baseChangeIso
    ``VasiuICM.FlatDescent.AlgebraDescentDatum.algEquiv
  valueUses ``VasiuICM.FlatDescent.AlgebraDescentDatum.baseChangeIso
    ``AlgebraicGeometry.pullbackSpecIso
  let some ci := env.find? ``VasiuICM.FlatDescent.AlgebraDescentDatum.descendedScheme
    | throwError "flat-descent guard: `descendedScheme` has disappeared"
  unless ci.type.getUsedConstants.contains ``AlgebraicGeometry.Scheme do
    throwError "flat-descent guard: the descended object is no longer an actual scheme"

/-! **Guard (5): non-vacuity.**  The cofree data witness that the descent-datum
structures are inhabited, so the theorems are not vacuous. -/

example : True := by
  have _h := VasiuICM.FlatDescent.cofree (R := ℤ) ℚ ℤ
  have _h2 := VasiuICM.FlatDescent.cofreeAlg (R := ℤ) ℚ ℤ
  trivial

/-! **Guard (6): no `sorry`, no nonstandard axioms.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in roundDecls do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      unless allowed.contains ax do
        throwError "flat-descent guard: `{n}` depends on the nonstandard axiom `{ax}`"

end VasiuICM.FlatDescentEffectivityGuards
