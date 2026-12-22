import RequestProject.Crystalline.Examples

/-!
# Audit guards for the actual abelian / `p`-divisible foundation (M-CRYS 1)

This module contains **no mathematics**.  It fails to elaborate — and therefore
fails `lake build` — if the geometric foundation of

* `RequestProject/Crystalline/GroupSchemeOver.lean`,
* `RequestProject/Crystalline/MultiplicationByN.lean`,
* `RequestProject/Crystalline/KernelGroupObject.lean`,
* `RequestProject/Crystalline/TorsionScheme.lean`,
* `RequestProject/Crystalline/AbelianSchemeCore.lean`,
* `RequestProject/Crystalline/PDivisibleTower.lean`,
* `RequestProject/Crystalline/PDivisibleGroup.lean`

regresses to placeholders.  Concretely it checks that

1. all the load-bearing carriers and constructions are present;
2. the group law, multiplication by `n` and the torsion schemes are really
   built from Mathlib's actual fibre product `CategoryTheory.Limits.pullback`
   and Mathlib's actual group-object structure, not from a `Points`-style
   stand-in;
3. the abelian-scheme carrier really uses Mathlib's actual morphism classes
   `AlgebraicGeometry.Smooth` and `AlgebraicGeometry.IsProper`;
4. the finite-locally-free boundary really uses Mathlib's actual
   `AlgebraicGeometry.IsFinite` and `AlgebraicGeometry.Flat` and is stated
   about the actually constructed torsion scheme;
5. none of the constructions or theorems of this round depends on `sorryAx` or
   on any axiom beyond the three standard ones.
-/

open Lean Elab Command Meta

namespace VasiuICM.CrystallineFoundationGuards

run_cmd liftTermElabM do
  let env ← getEnv
  -- 1. all carriers and constructions of the round are present
  let required : List Name :=
    [`VasiuICM.GroupSchemeOver, `VasiuICM.CommGroupSchemeOver,
     `VasiuICM.CommGroupSchemeOver.trivial, `VasiuICM.CommGroupSchemeOver.prod,
     `VasiuICM.CommGroupSchemeOver.baseChange,
     `VasiuICM.CommGroupSchemeOver.mulByN,
     `VasiuICM.CommGroupSchemeOver.mulByN_zero,
     `VasiuICM.CommGroupSchemeOver.mulByN_one,
     `VasiuICM.CommGroupSchemeOver.mulByN_add,
     `VasiuICM.CommGroupSchemeOver.mulByN_mul,
     `VasiuICM.CommGroupSchemeOver.mulByN_baseChange,
     `VasiuICM.kerSubgroup, `VasiuICM.kerFunctor,
     `VasiuICM.grpObjOfKernelRepresentableBy,
     `VasiuICM.CommGroupSchemeOver.torsionCarrier,
     `VasiuICM.CommGroupSchemeOver.torsionIncl,
     `VasiuICM.CommGroupSchemeOver.torsionStruct,
     `VasiuICM.CommGroupSchemeOver.torsion,
     `VasiuICM.CommGroupSchemeOver.torsionBaseChange,
     `VasiuICM.CommGroupSchemeOver.torsionMap,
     `VasiuICM.CommGroupSchemeOver.torsionMulBy,
     `VasiuICM.HasGeometricallyConnectedFibres,
     `VasiuICM.AbelianSchemeCore, `VasiuICM.AbelianSchemeCore.torsion,
     `VasiuICM.IsFiniteLocallyFreeMorphism,
     `VasiuICM.AbelianSchemeTorsionFiniteFlatTheorem,
     `VasiuICM.TorsionTowerData,
     `VasiuICM.AbelianSchemeCore.pDivisibleTorsionTower,
     `VasiuICM.PDivisibleGroup, `VasiuICM.PDivisibleGroup.trivial,
     `VasiuICM.Examples.trivialAbelianScheme,
     `VasiuICM.Examples.trivialAbelianScheme_torsionFiniteFlat]
  for declName in required do
    unless env.contains declName do
      throwError "crystalline foundation regression: `{declName}` is missing"
  -- 2. the constructions are actual fibre-product constructions
  let usesConstant (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "crystalline foundation regression: `{declName}` is missing"
    let some val := (info.value? (allowOpaque := true))
      | throwError "crystalline foundation regression: `{declName}` has no value, so it \
          is no longer an actual construction"
    unless val.getUsedConstants.contains needed do
      throwError "crystalline foundation regression: `{declName}` no longer unfolds to \
        `{needed}`"
  usesConstant `VasiuICM.sqOver `CategoryTheory.Limits.pullback
  usesConstant `VasiuICM.CommGroupSchemeOver.torsionCarrier
    `CategoryTheory.Limits.pullback
  usesConstant `VasiuICM.CommGroupSchemeOver.torsionIncl
    `CategoryTheory.Limits.pullback.fst
  usesConstant `VasiuICM.CommGroupSchemeOver.torsionStruct
    `CategoryTheory.Limits.pullback.snd
  usesConstant `VasiuICM.CommGroupSchemeOver.torsionMap `CategoryTheory.Limits.pullback.lift
  usesConstant `VasiuICM.CommGroupSchemeOver.mulByNOver `HPow.hPow
  usesConstant `VasiuICM.GroupSchemeOver.grpObj `CategoryTheory.GrpObj.mk
  -- 3. the abelian-scheme carrier uses the actual Mathlib morphism classes
  let typeUsesConstant (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "crystalline foundation regression: `{declName}` is missing"
    unless info.type.getUsedConstants.contains needed do
      throwError "crystalline foundation regression: the type of `{declName}` no longer \
        mentions `{needed}`"
  typeUsesConstant `VasiuICM.AbelianSchemeCore.smooth_hom `AlgebraicGeometry.Smooth
  typeUsesConstant `VasiuICM.AbelianSchemeCore.isProper_hom `AlgebraicGeometry.IsProper
  -- 4. the finite-locally-free boundary uses the actual Mathlib morphism classes
  usesConstant `VasiuICM.IsFiniteLocallyFreeMorphism `AlgebraicGeometry.IsFinite
  usesConstant `VasiuICM.IsFiniteLocallyFreeMorphism `AlgebraicGeometry.Flat
  usesConstant `VasiuICM.AbelianSchemeTorsionFiniteFlatTheorem
    `VasiuICM.AbelianSchemeCore.torsion
  -- 5. no `sorryAx`, no nonstandard axioms
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for declName in required do
    let axioms ← collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "crystalline foundation regression: `{declName}` depends on the \
          nonstandard axiom `{ax}`"

end VasiuICM.CrystallineFoundationGuards
