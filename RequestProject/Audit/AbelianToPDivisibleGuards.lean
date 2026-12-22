import RequestProject.Crystalline.AbelianBaseChange

/-!
# Audit guards for the abelian → `p`-divisible bridge (M-CRYS 2)

This module contains **no mathematics**.  It fails to elaborate — and therefore
fails `lake build` — if the bridge

```text
AbelianSchemeCore S  ⟶  PDivisibleGroup S p
```

of

* `RequestProject/Crystalline/TorsionHom.lean`,
* `RequestProject/Crystalline/TorsionOfTorsion.lean`,
* `RequestProject/Crystalline/AbelianIsogeny.lean`,
* `RequestProject/Crystalline/AbelianPDivisibleGroup.lean`,
* `RequestProject/Crystalline/TorsionBaseChange.lean`,
* `RequestProject/Crystalline/AbelianBaseChange.lean`

regresses.  Concretely it checks that

1. all the load-bearing declarations of the round are present;
2. the constructed `p`-divisible group is built from the **actual** torsion
   schemes, the **actual** transition morphisms and the **actual**
   Barsotti–Tate isomorphism `A[p^n] ≅ A[p^(n+1)][p^n]` — it cannot regress to
   arbitrary supplied stage data;
3. the pathway no longer passes through the broad finite-flat boundary
   `AbelianSchemeTorsionFiniteFlatTheorem`: no declaration of the bridge
   mentions it, transitively, inside the project namespace;
4. the single remaining classical input is stated with Mathlib's actual
   morphism classes `AlgebraicGeometry.Flat` and
   `AlgebraicGeometry.LocallyQuasiFinite` about the actual morphism
   `CommGroupSchemeOver.mulByN`, and is not a bare finite-flat predicate;
5. finiteness of the torsion schemes is really derived from Mathlib's Zariski
   main theorem and base change, not assumed;
6. none of these declarations depends on `sorryAx` or on any axiom beyond the
   three standard ones.
-/

open Lean Elab Command Meta

namespace VasiuICM.AbelianToPDivisibleGuards

run_cmd liftTermElabM do
  let env ← getEnv
  -- 1. all load-bearing declarations of the round are present
  let required : List Name :=
    [`VasiuICM.isMonHom_of_pointwise,
     `VasiuICM.isMonHom_of_kernel_representableBy,
     `VasiuICM.CommGroupSchemeOver.torsionInclOver,
     `VasiuICM.CommGroupSchemeOver.isMonHom_torsionInclOver,
     `VasiuICM.CommGroupSchemeOver.torsion_mulByN_comp_torsionIncl,
     `VasiuICM.CommGroupSchemeOver.torsion_one_comp_torsionIncl,
     `VasiuICM.CommGroupSchemeOver.mono_torsionIncl,
     `VasiuICM.CommGroupSchemeOver.torsion_mulByN_self,
     `VasiuICM.CommGroupSchemeOver.torsionTorsionHom,
     `VasiuICM.CommGroupSchemeOver.torsionTorsionIso,
     `VasiuICM.CommGroupSchemeOver.torsionTorsionIso_hom_comp_incl,
     `VasiuICM.AbelianSchemeCore.pTorsionIso,
     `VasiuICM.AbelianSchemeCore.pTorsionIso_hom_comp_incl,
     `VasiuICM.locallyOfFinitePresentation_of_comp,
     `VasiuICM.AbelianSchemeCore.isProper_mulByN,
     `VasiuICM.AbelianSchemeCore.locallyOfFinitePresentation_mulByN,
     `VasiuICM.AbelianSchemeCore.isFinite_mulByN_of_locallyQuasiFinite,
     `VasiuICM.AbelianSchemeCore.IsogenyTheorem,
     `VasiuICM.AbelianSchemeCore.IsogenyTheorem.pow,
     `VasiuICM.AbelianSchemeCore.isFiniteLocallyFreeMorphism_torsion_of_isogeny,
     `VasiuICM.AbelianSchemeCore.torsionFiniteFlat_of_isogeny,
     `VasiuICM.AbelianSchemeCore.pDivisibleGroup_of_isogeny,
     `VasiuICM.Examples.trivialAbelianScheme_isogenyTheorem,
     `VasiuICM.CommGroupSchemeOver.torsionBaseChangeIso,
     `VasiuICM.CommGroupSchemeOver.torsionBaseChangeIso_comp_transition,
     `VasiuICM.CommGroupSchemeOver.isPullback_mulByN_baseChange,
     `VasiuICM.AbelianSchemeCore.baseChange,
     `VasiuICM.AbelianSchemeCore.IsogenyTheorem.baseChange,
     `VasiuICM.AbelianSchemeCore.pDivisibleGroup_baseChange,
     `VasiuICM.AbelianSchemeCore.pDivisibleGroup_baseChange_stageIso]
  for declName in required do
    unless env.contains declName do
      throwError "abelian → p-divisible regression: `{declName}` is missing"
  let usesConstant (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "abelian → p-divisible regression: `{declName}` is missing"
    let some val := (info.value? (allowOpaque := true))
      | throwError "abelian → p-divisible regression: `{declName}` has no value, so it \
          is no longer an actual construction"
    unless val.getUsedConstants.contains needed do
      throwError "abelian → p-divisible regression: `{declName}` no longer uses \
        `{needed}`"
  let typeUsesConstant (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "abelian → p-divisible regression: `{declName}` is missing"
    unless info.type.getUsedConstants.contains needed do
      throwError "abelian → p-divisible regression: the type of `{declName}` no longer \
        mentions `{needed}`"
  -- 2/3. compute the transitive closure of the constructed `p`-divisible group
  -- inside the project namespace (auxiliary proof declarations included)
  let closure : TermElabM NameSet := do
    let rec visit (fuel : Nat) (seen : NameSet) (todo : List Name) : TermElabM NameSet := do
      match fuel, todo with
      | 0, _ => pure seen
      | _, [] => pure seen
      | (f + 1), (declName :: rest) =>
        if seen.contains declName then
          visit f seen rest
        else
          let seen := seen.insert declName
          let next : List Name :=
            match env.find? declName with
            | some info =>
              let fromType := info.type.getUsedConstants.toList
              let fromValue :=
                match (info.value? (allowOpaque := true)) with
                | some v => v.getUsedConstants.toList
                | none => []
              (fromType ++ fromValue).filter fun c => (`VasiuICM : Name).isPrefixOf c
            | none => []
          visit f seen (next ++ rest)
    visit 200000 {} [`VasiuICM.AbelianSchemeCore.pDivisibleGroup_of_isogeny]
  let used ← closure
  -- 2. the p-divisible group is built from the actual torsion data
  let mustUse : List Name :=
    [`VasiuICM.AbelianSchemeCore.torsionStage,
     `VasiuICM.AbelianSchemeCore.torsionTransition,
     `VasiuICM.AbelianSchemeCore.pTorsionIso,
     `VasiuICM.CommGroupSchemeOver.torsion_mulByN_self,
     `VasiuICM.AbelianSchemeCore.isFiniteLocallyFreeMorphism_torsion_of_isogeny]
  for declName in mustUse do
    unless used.contains declName do
      throwError "abelian → p-divisible regression: the constructed `p`-divisible group \
        no longer uses `{declName}`, so its stages may be arbitrary supplied data"
  usesConstant `VasiuICM.CommGroupSchemeOver.torsionTorsionHom
    `CategoryTheory.Limits.pullback.lift
  -- 3. the pathway does not pass through the broad finite-flat boundary
  if used.contains `VasiuICM.AbelianSchemeTorsionFiniteFlatTheorem then
    throwError "abelian → p-divisible regression: the bridge again depends on the broad \
      boundary `VasiuICM.AbelianSchemeTorsionFiniteFlatTheorem`"
  -- 4. the isolated classical input is stated with the actual Mathlib classes
  usesConstant `VasiuICM.AbelianSchemeCore.IsogenyTheorem `AlgebraicGeometry.Flat
  usesConstant `VasiuICM.AbelianSchemeCore.IsogenyTheorem
    `AlgebraicGeometry.LocallyQuasiFinite
  usesConstant `VasiuICM.AbelianSchemeCore.IsogenyTheorem
    `VasiuICM.CommGroupSchemeOver.mulByN
  -- 5. finiteness is derived, not assumed
  usesConstant `VasiuICM.AbelianSchemeCore.isFinite_mulByN_of_locallyQuasiFinite
    `AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite
  typeUsesConstant `VasiuICM.AbelianSchemeCore.isFiniteLocallyFreeMorphism_torsion_of_isogeny
    `VasiuICM.IsFiniteLocallyFreeMorphism
  -- 6. no `sorryAx`, no nonstandard axioms
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for declName in required do
    let axioms ← collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "abelian → p-divisible regression: `{declName}` depends on the \
          nonstandard axiom `{ax}`"

end VasiuICM.AbelianToPDivisibleGuards
