import RequestProject.Verified.TameFiniteEtaleInvariantFieldBase
import RequestProject.Verified.TameInvariantRetract

/-!
# Audit guards for the field-base tame-invariants round

This module contains **no new mathematics**.  It fails to elaborate — and therefore fails
`lake build` — if the round that proved the field-base case of the finite-étale invariant
input regresses.  Concretely it checks that

1. all declarations of the round are present;
2. the field-base theorems really are unconditional: their types do not mention the
   project's assumed package `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`, nor a
   tameness hypothesis `IsUnit`, nor a module-finiteness hypothesis;
3. the field-base theorems really are about `Algebra.Etale` for a `Subalgebra` /
   `FixedPoints.subalgebra` over a `Field`, and the fixed-point corollary goes through the
   subalgebra theorem;
4. the Reynolds results (flatness and finiteness of the invariants over an arbitrary base)
   do carry the tameness hypothesis they need and go through the retraction;
5. the hypotheses are satisfiable (non-vacuity witnesses below);
6. none of these declarations depends on `sorryAx` or on any axiom beyond the three
   standard ones.

The general-base package has since been discharged; the guards for that later round live in
`RequestProject/Audit/TameInvariantEtaleGuards.lean`.
-/

open Lean Elab Command Meta

namespace VasiuICM.TameFiniteEtaleInvariantFieldBaseGuards

open VasiuICM.Verified

/-- Non-vacuity witness: `ℚ × ℚ`, presented as `Fin 2 → ℚ`, is a genuinely nontrivial
étale `ℚ`-algebra, so the hypotheses of the field-base theorems are satisfiable. -/
theorem etale_pi_two : Algebra.Etale ℚ (Fin 2 → ℚ) :=
  (Algebra.Etale.iff_exists_algEquiv_prod ℚ (Fin 2 → ℚ)).mpr
    ⟨Fin 2, inferInstance, fun _ => ℚ, fun _ => inferInstance, fun _ => inferInstance,
      AlgEquiv.refl, fun _ => ⟨inferInstance, inferInstance⟩⟩

/-- Non-vacuity witness for `VasiuICM.Verified.etale_subalgebra_of_etale_over_field`: the
diagonal `ℚ ⊆ ℚ × ℚ` — which is exactly the invariant subalgebra of the swap involution —
is étale over `ℚ`. -/
example : Algebra.Etale ℚ (⊥ : Subalgebra ℚ (Fin 2 → ℚ)) :=
  letI := etale_pi_two
  etale_subalgebra_of_etale_over_field (⊥ : Subalgebra ℚ (Fin 2 → ℚ))

/-- Non-vacuity witness for the group form: the hypotheses of
`VasiuICM.Verified.etale_fixedPoints_of_etale_over_field` are satisfiable (here by the
trivial group acting on the étale `ℚ`-algebra `Fin 2 → ℚ`). -/
example : True := by
  letI := etale_pi_two
  have _h := etale_fixedPoints_of_etale_over_field
    (1 : PUnit.{1} →* ((Fin 2 → ℚ) ≃ₐ[ℚ] (Fin 2 → ℚ)))
  trivial

/-- Non-vacuity witness for the Reynolds results: over `ℚ`, the trivial group acting on
`Fin 2 → ℚ` has invertible order, so the flatness and finiteness conclusions are not
vacuous. -/
example : True := by
  have _hflat := flat_fixedPoints_of_hom (1 : PUnit.{1} →* ((Fin 2 → ℚ) ≃ₐ[ℚ] (Fin 2 → ℚ)))
    (by simp)
  have _hfin := finite_fixedPoints_of_hom (1 : PUnit.{1} →* ((Fin 2 → ℚ) ≃ₐ[ℚ] (Fin 2 → ℚ)))
    (by simp)
  trivial

run_cmd liftTermElabM do
  let env ← getEnv
  let required : List Name :=
    [`VasiuICM.Verified.isSeparable_quotient_of_subalgebra_of_etale,
     `VasiuICM.Verified.etale_subalgebra_of_etale_over_field,
     `VasiuICM.Verified.etale_fixedPoints_of_etale_over_field,
     `VasiuICM.Verified.reynolds,
     `VasiuICM.Verified.reynolds_comp_val,
     `VasiuICM.Verified.reynolds_surjective,
     `VasiuICM.Verified.flat_fixedPoints_of_isUnit_card,
     `VasiuICM.Verified.finite_fixedPoints_of_isUnit_card,
     `VasiuICM.Verified.flat_fixedPoints_of_hom,
     `VasiuICM.Verified.finite_fixedPoints_of_hom]
  for declName in required do
    unless env.contains declName do
      throwError "field-base tame-invariants regression: `{declName}` is missing"
  let typeUses (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "field-base tame-invariants regression: `{declName}` is missing"
    unless info.type.getUsedConstants.contains needed do
      throwError "field-base tame-invariants regression: the type of `{declName}` no \
        longer mentions `{needed}`"
  let typeAvoids (declName : Name) (forbidden : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "field-base tame-invariants regression: `{declName}` is missing"
    if info.type.getUsedConstants.contains forbidden then
      throwError "field-base tame-invariants regression: the type of `{declName}` has \
        regained `{forbidden}`"
  let valueUses (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "field-base tame-invariants regression: `{declName}` is missing"
    let some val := (info.value? (allowOpaque := true))
      | throwError "field-base tame-invariants regression: `{declName}` has no value"
    unless val.getUsedConstants.contains needed do
      throwError "field-base tame-invariants regression: `{declName}` no longer goes \
        through `{needed}`"
  -- 2. the field-base theorems are unconditional, tameness-free and finiteness-free
  for declName in [`VasiuICM.Verified.etale_subalgebra_of_etale_over_field,
      `VasiuICM.Verified.etale_fixedPoints_of_etale_over_field] do
    for forbidden in [`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage, `IsUnit,
        `Module.Finite] do
      typeAvoids declName forbidden
  -- 3. they say what they are supposed to say
  for needed in [`Algebra.Etale, `Subalgebra, `Field] do
    typeUses `VasiuICM.Verified.etale_subalgebra_of_etale_over_field needed
  for needed in [`Algebra.Etale, `FixedPoints.subalgebra, `Field, `MulSemiringAction.compHom] do
    typeUses `VasiuICM.Verified.etale_fixedPoints_of_etale_over_field needed
  valueUses `VasiuICM.Verified.etale_fixedPoints_of_etale_over_field
    `VasiuICM.Verified.etale_subalgebra_of_etale_over_field
  valueUses `VasiuICM.Verified.etale_subalgebra_of_etale_over_field
    `VasiuICM.Verified.isSeparable_quotient_of_subalgebra_of_etale
  -- 4. the arbitrary-base Reynolds results keep their tameness hypothesis and their proof
  for declName in [`VasiuICM.Verified.flat_fixedPoints_of_isUnit_card,
      `VasiuICM.Verified.finite_fixedPoints_of_isUnit_card] do
    typeUses declName `IsUnit
    typeUses declName `FixedPoints.subalgebra
    typeAvoids declName `Field
    valueUses declName `VasiuICM.Verified.reynolds
  typeUses `VasiuICM.Verified.flat_fixedPoints_of_isUnit_card `Module.Flat
  typeUses `VasiuICM.Verified.finite_fixedPoints_of_isUnit_card `Module.Finite
  valueUses `VasiuICM.Verified.flat_fixedPoints_of_isUnit_card `Module.Flat.of_retract
  -- 6. no `sorryAx`, no nonstandard axioms
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for declName in required do
    let axioms ← collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "field-base tame-invariants regression: `{declName}` depends on the \
          nonstandard assumption `{ax}`"

end VasiuICM.TameFiniteEtaleInvariantFieldBaseGuards
