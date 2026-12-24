import RequestProject.Verified.SourceDerivedCompletedLocalTameFree

/-!
# Audit guards for the tame-invariants discharge round

This module contains **no new mathematics**.  It fails to elaborate — and therefore fails
`lake build` — if the round that discharged
`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage` regresses.  Concretely it checks
that

1. all declarations of the round are present;
2. `VasiuICM.Verified.etale_fixedPoints_of_tame` really is the unconditional integral
   statement: its type mentions `Algebra.Etale`, `FixedPoints.subalgebra` and the tameness
   hypothesis `IsUnit`, and does *not* mention a `Field` hypothesis nor the project's
   package `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`;
3. the proof really goes through the three advertised ingredients (the Reynolds
   flatness/finiteness results, the field-fibre theorem, and the fibrewise unramifiedness
   criterion);
4. `VasiuICM.Verified.tameFiniteEtaleInvariantPackage` genuinely discharges the package: it
   is a hypothesis-free statement whose type is the package itself;
5. the downstream completed-local theorem
   `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_tameFree` no longer
   mentions the package, while still mentioning the packages that remain assumed;
6. the hypotheses are satisfiable, by a genuinely nontrivial tame action (the symmetric
   group on two letters permuting the coordinates of the étale `ℚ`-algebra `Fin 2 → ℚ`);
7. none of these declarations depends on `sorryAx` or on any axiom beyond the three
   standard ones.
-/

open Lean Elab Command Meta

namespace VasiuICM.TameInvariantEtaleGuards

open VasiuICM.Verified

/-- Coordinate permutation of `Fin 2 → ℚ` attached to a permutation of `Fin 2`, used as a
nontrivial non-vacuity witness for the tame-invariants theorems. -/
noncomputable def permAlgEquiv (e : Equiv.Perm (Fin 2)) :
    (Fin 2 → ℚ) ≃ₐ[ℚ] (Fin 2 → ℚ) where
  toFun f := f ∘ e.symm
  invFun f := f ∘ e
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate permutation action of `Equiv.Perm (Fin 2)` on `Fin 2 → ℚ`, as a group
homomorphism into the `ℚ`-algebra automorphisms — the shape required by
`VasiuICM.Verified.etale_fixedPoints_of_hom`. -/
noncomputable def permAction :
    Equiv.Perm (Fin 2) →* ((Fin 2 → ℚ) ≃ₐ[ℚ] (Fin 2 → ℚ)) where
  toFun := permAlgEquiv
  map_one' := by ext f i; rfl
  map_mul' e₁ e₂ := by ext f i; rfl

/-- Non-vacuity witness: `Fin 2 → ℚ` is a genuinely nontrivial étale `ℚ`-algebra. -/
theorem etale_pi_two_rat : Algebra.Etale ℚ (Fin 2 → ℚ) :=
  (Algebra.Etale.iff_exists_algEquiv_prod ℚ (Fin 2 → ℚ)).mpr
    ⟨Fin 2, inferInstance, fun _ => ℚ, fun _ => inferInstance, fun _ => inferInstance,
      AlgEquiv.refl, fun _ => ⟨inferInstance, inferInstance⟩⟩

/-- Non-vacuity witness for `VasiuICM.Verified.etale_fixedPoints_of_tame`: the invariants of
the (nontrivial, order-two, tame) coordinate-swap action on the étale `ℚ`-algebra
`Fin 2 → ℚ` are étale over `ℚ`. -/
theorem etale_swap_invariants : Algebra.Etale ℚ
    (letI : MulSemiringAction (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) :=
      MulSemiringAction.compHom _ permAction
     letI : SMulCommClass (Equiv.Perm (Fin 2)) ℚ (Fin 2 → ℚ) := SMul.comp.smulCommClass ⇑permAction
     FixedPoints.subalgebra ℚ (Fin 2 → ℚ) (Equiv.Perm (Fin 2))) :=
  etale_fixedPoints_of_hom permAction inferInstance etale_pi_two_rat (by simp)

run_cmd liftTermElabM do
  let env ← getEnv
  let required : List Name :=
    [`VasiuICM.Verified.baseChangeAction,
     `VasiuICM.Verified.baseChangeMap,
     `VasiuICM.Verified.baseChangeMap_injective,
     `VasiuICM.Verified.range_baseChangeMap_eq_fixed,
     `VasiuICM.Verified.baseChangeFixedSubalgebra,
     `VasiuICM.Verified.baseChangeEquivFixedPoints,
     `VasiuICM.Verified.etale_baseChange_fixedPoints_over_field,
     `VasiuICM.Verified.formallyUnramified_of_residueField_fibres,
     `VasiuICM.Verified.finitePresentation_fixedPoints_of_isUnit_card,
     `VasiuICM.Verified.etale_fixedPoints_of_tame,
     `VasiuICM.Verified.etale_fixedPoints_of_hom,
     `VasiuICM.Verified.tameFiniteEtaleInvariantPackage,
     `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_tameFree]
  for declName in required do
    unless env.contains declName do
      throwError "tame-invariants discharge regression: `{declName}` is missing"
  let typeUses (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "tame-invariants discharge regression: `{declName}` is missing"
    unless info.type.getUsedConstants.contains needed do
      throwError "tame-invariants discharge regression: the type of `{declName}` no \
        longer mentions `{needed}`"
  let typeAvoids (declName : Name) (forbidden : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "tame-invariants discharge regression: `{declName}` is missing"
    if info.type.getUsedConstants.contains forbidden then
      throwError "tame-invariants discharge regression: the type of `{declName}` has \
        regained `{forbidden}`"
  let valueUses (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "tame-invariants discharge regression: `{declName}` is missing"
    let some val := (info.value? (allowOpaque := true))
      | throwError "tame-invariants discharge regression: `{declName}` has no value"
    unless val.getUsedConstants.contains needed do
      throwError "tame-invariants discharge regression: `{declName}` no longer goes \
        through `{needed}`"
  -- 2. the integral theorem is unconditional and field-free
  for needed in [`Algebra.Etale, `FixedPoints.subalgebra, `IsUnit, `Module.Finite] do
    typeUses `VasiuICM.Verified.etale_fixedPoints_of_tame needed
  for forbidden in [`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage, `Field] do
    typeAvoids `VasiuICM.Verified.etale_fixedPoints_of_tame forbidden
  -- 3. the proof goes through the advertised ingredients
  for needed in [`VasiuICM.Verified.flat_fixedPoints_of_isUnit_card,
      `VasiuICM.Verified.finite_fixedPoints_of_isUnit_card,
      `VasiuICM.Verified.finitePresentation_fixedPoints_of_isUnit_card,
      `VasiuICM.Verified.formallyUnramified_of_residueField_fibres,
      `VasiuICM.Verified.etale_baseChange_fixedPoints_over_field,
      `Algebra.Etale.of_formallyUnramified_of_flat] do
    valueUses `VasiuICM.Verified.etale_fixedPoints_of_tame needed
  valueUses `VasiuICM.Verified.etale_baseChange_fixedPoints_over_field
    `VasiuICM.Verified.etale_subalgebra_of_etale_over_field
  valueUses `VasiuICM.Verified.etale_baseChange_fixedPoints_over_field
    `VasiuICM.Verified.baseChangeEquivFixedPoints
  valueUses `VasiuICM.Verified.formallyUnramified_of_residueField_fibres
    `KaehlerDifferential.tensorKaehlerEquivBase
  -- 4. the package really is discharged, with no hypotheses left
  typeUses `VasiuICM.Verified.tameFiniteEtaleInvariantPackage
    `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage
  do
    let some info := env.find? `VasiuICM.Verified.tameFiniteEtaleInvariantPackage
      | throwError "tame-invariants discharge regression: the discharge is missing"
    unless info.type.isConst do
      throwError "tame-invariants discharge regression: \
        `VasiuICM.Verified.tameFiniteEtaleInvariantPackage` has acquired hypotheses"
  -- 5. the downstream completed-local theorem has shed the package
  typeAvoids `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_tameFree
    `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage
  typeAvoids `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_tameFree
    `VasiuICM.Conditional.LocalizationTameInvariantPackage
  for needed in [`VasiuICM.Conditional.StrictHenselianEtaleLocalTrivialityPackage,
      `VasiuICM.Conditional.FiniteProductLocalizationPackage,
      `VasiuICM.Conditional.FiniteProductEtaleFactorPackage] do
    typeUses `VasiuICM.Verified.sectioned_finite_twoGroup_completedCover_isEtale_tameFree needed
  -- 7. no `sorryAx`, no nonstandard axioms
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for declName in
      `VasiuICM.TameInvariantEtaleGuards.etale_swap_invariants :: required do
    let axioms ← collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "tame-invariants discharge regression: `{declName}` depends on the \
          nonstandard assumption `{ax}`"

end VasiuICM.TameInvariantEtaleGuards
