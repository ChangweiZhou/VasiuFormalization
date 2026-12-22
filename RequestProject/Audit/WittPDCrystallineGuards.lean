import RequestProject.Crystalline.CrystalOfModules

/-!
# Audit guards for the Witt / PD / crystalline foundation (M-CRYS 3)

This module contains **no mathematics**.  It fails to elaborate — and therefore
fails `lake build` — if the arithmetic and PD foundation of

* `RequestProject/Crystalline/PadicDividedPowers.lean`,
* `RequestProject/Crystalline/WittBase.lean`,
* `RequestProject/Crystalline/WittTruncated.lean`,
* `RequestProject/Crystalline/PDThickening.lean`,
* `RequestProject/Crystalline/PDThickeningExamples.lean`,
* `RequestProject/Crystalline/CrystalOfModules.lean`

regresses to placeholders.  Concretely it checks that

1. all the load-bearing carriers and constructions are present;
2. the Witt-vector objects are Mathlib's actual `WittVector` /
   `TruncatedWittVector` and their actual `truncate` maps, not private
   rewrappings;
3. the PD data are Mathlib's actual `DividedPowers` carrier (whose fields are
   the PD axioms as equalities) and Mathlib's actual `IsDPMorphism`, so that no
   free predicate `HasDividedPowers : Prop` can creep in;
4. the crystalline test category really carries `DividedPowers` data and
   nilpotence of the ideal, and the crystal shell really uses the test
   category;
5. none of the declarations of this round depends on `sorryAx` or on any axiom
   beyond the three standard ones.
-/

open Lean Elab Command Meta

namespace Va3.WittPDCrystallineGuards

run_cmd liftTermElabM do
  let env ← getEnv
  -- 1. all carriers and constructions of the round are present
  let required : List Name :=
    [`Va3.PadicDividedPowers.pdivFactorial,
     `Va3.PadicDividedPowers.factorial_mul_pdivFactorial,
     `Va3.PadicDividedPowers.dvd_pdivFactorial,
     `Va3.PadicDividedPowers.padicDividedPowers,
     `Va3.PadicDividedPowers.padicDividedPowers_dpow,
     `Va3.PadicDividedPowers.padicDividedPowers_dpow_mem_span_self,
     `Va3.WittBase.residue, `Va3.WittBase.ker_residue,
     `Va3.WittBase.sigma, `Va3.WittBase.residue_sigma,
     `Va3.WittBase.isUnit_natCast_of_not_dvd,
     `Va3.WittBase.instCharZero,
     `Va3.WittBase.isDiscreteValuationRing,
     `Va3.WittBase.isAdicComplete_span_p,
     `Va3.WittBase.wittDividedPowers,
     `Va3.WittBase.wittDividedPowers_dpow,
     `Va3.WittTruncated.wittTruncate, `Va3.WittTruncated.transition,
     `Va3.WittTruncated.transition_comp_wittTruncate,
     `Va3.WittTruncated.transition_comp,
     `Va3.WittTruncated.iInf_ker_wittTruncate,
     `Va3.WittTruncated.ker_wittTruncate,
     `Va3.WittTruncated.p_pow_eq_zero,
     `Va3.WittTruncated.span_p_pow_eq_bot,
     `Va3.WittTruncated.truncatedResidue,
     `Va3.WittTruncated.ker_truncatedResidue,
     `Va3.WittTruncated.truncatedWittDividedPowers,
     `Va3.WittTruncated.isDPMorphism_wittTruncate,
     `Va3.WittTruncated.isDPMorphism_transition,
     `Va3.Crystalline.PDThickening,
     `Va3.Crystalline.PDThickening.Hom,
     `Va3.Crystalline.PDThickening.category,
     `Va3.Crystalline.PDThickening.restrictBase,
     `Va3.Crystalline.trivialThickening,
     `Va3.Crystalline.wittThickening,
     `Va3.Crystalline.wittTransitionHom,
     `Va3.Crystalline.wittTransitionHom_comp,
     `Va3.Crystalline.CrystalOfModules,
     `Va3.Crystalline.structureCrystal]
  for declName in required do
    unless env.contains declName do
      throwError "M-CRYS 3 regression: `{declName}` is missing"
  -- 2/3/4. the constructions really unfold to the actual Mathlib carriers
  let usesConstant (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "M-CRYS 3 regression: `{declName}` is missing"
    let some val := (info.value? (allowOpaque := true))
      | throwError "M-CRYS 3 regression: `{declName}` has no value, so it is no longer \
          an actual construction"
    unless val.getUsedConstants.contains needed do
      throwError "M-CRYS 3 regression: `{declName}` no longer unfolds to `{needed}`"
  let typeUsesConstant (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "M-CRYS 3 regression: `{declName}` is missing"
    unless info.type.getUsedConstants.contains needed do
      throwError "M-CRYS 3 regression: the type of `{declName}` no longer mentions \
        `{needed}`"
  -- the Witt objects are Mathlib's
  usesConstant `Va3.WittBase.residue `WittVector.constantCoeff
  usesConstant `Va3.WittBase.sigma `WittVector.frobeniusEquiv
  usesConstant `Va3.WittTruncated.wittTruncate `WittVector.truncate
  usesConstant `Va3.WittTruncated.transition `TruncatedWittVector.truncate
  usesConstant `Va3.WittTruncated.W `TruncatedWittVector
  typeUsesConstant `Va3.WittTruncated.transition `Va3.WittTruncated.W
  -- the PD data are Mathlib's actual `DividedPowers`
  typeUsesConstant `Va3.PadicDividedPowers.padicDividedPowers `DividedPowers
  typeUsesConstant `Va3.WittBase.wittDividedPowers `DividedPowers
  typeUsesConstant `Va3.WittTruncated.truncatedWittDividedPowers `DividedPowers
  typeUsesConstant `Va3.WittTruncated.isDPMorphism_wittTruncate
    `DividedPowers.IsDPMorphism
  typeUsesConstant `Va3.WittTruncated.isDPMorphism_transition
    `DividedPowers.IsDPMorphism
  usesConstant `Va3.WittTruncated.truncatedWittDividedPowers
    `DividedPowers.Quotient.OfSurjective.dividedPowers
  -- the test category carries actual PD data, nilpotence and a base compatibility
  for fieldName in [`Va3.Crystalline.PDThickening.dp,
      `Va3.Crystalline.PDThickening.nilpotent,
      `Va3.Crystalline.PDThickening.compat,
      `Va3.Crystalline.PDThickening.J_eq_ker,
      `Va3.Crystalline.PDThickening.proj_surjective] do
    unless env.contains fieldName do
      throwError "M-CRYS 3 regression: the PD thickening carrier lost the field \
        `{fieldName}`"
  typeUsesConstant `Va3.Crystalline.PDThickening.dp `DividedPowers
  typeUsesConstant `Va3.Crystalline.PDThickening.compat `DividedPowers.IsDPMorphism
  typeUsesConstant `Va3.Crystalline.PDThickening.Hom.isDP `DividedPowers.IsDPMorphism
  -- the crystal shell is a functor on the actual test category
  typeUsesConstant `Va3.Crystalline.CrystalOfModules.map `Va3.Crystalline.PDThickening
  typeUsesConstant `Va3.Crystalline.CrystalOfModules.isBaseChange
    `Va3.Crystalline.PDThickening
  -- the Witt example really is an object of the test category over `W(k)`
  typeUsesConstant `Va3.Crystalline.wittThickening `Va3.WittBase.wittDividedPowers
  usesConstant `Va3.Crystalline.wittThickening `Va3.WittTruncated.truncatedResidue
  usesConstant `Va3.Crystalline.wittThickening
    `Va3.WittTruncated.truncatedWittDividedPowers
  -- 5. no `sorryAx`, no nonstandard axioms
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for declName in required do
    let axioms ← collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "M-CRYS 3 regression: `{declName}` depends on the nonstandard \
          assumption `{ax}`"

end Va3.WittPDCrystallineGuards
