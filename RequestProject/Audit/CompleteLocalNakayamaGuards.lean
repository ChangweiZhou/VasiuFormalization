import RequestProject.Verified.CompletedLocalEquivUnconditional

/-!
# Audit guards for the discharged Cohen/Nakayama complete-local input

This module contains **no new mathematics**.  It fails to elaborate — and therefore fails
`lake build` — if the round that turned the complete-local surjectivity input of
Proposition `prop:completed-local` (equation (6.4)) of
`Vasiu_integral_models_streamlined.tex` into a theorem regresses.  Concretely it checks
that

1. all the declarations of the round are present;
2. the complete-local theorem does **not** take the previously assumed package
   `VasiuICM.CompleteLocalTangentSurjectivityPackage` as a hypothesis, and really is a
   statement about adic completeness, residue fields and maximal ideals;
3. the discharged package really is proved from that theorem;
4. the unconditional completed-local bridges do not mention the package in their
   *types* while their *values* really go through the proved package (so they cannot
   have been produced by smuggling the hypothesis back in);
5. the hypotheses of the complete-local theorem are satisfiable (non-vacuity witness
   below), so the theorem is not vacuously true;
6. none of these declarations depends on `sorryAx` or on any axiom beyond the three
   standard ones.
-/

open Lean Elab Command Meta
open IsLocalRing

namespace VasiuICM.CompleteLocalNakayamaGuards

/-- Non-vacuity witness: the hypotheses of
`VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent` are simultaneously
satisfiable (here by the identity of the `3`-adic integers, a complete Noetherian local
ring), so the theorem is not vacuous. -/
example : Function.Surjective (RingHom.id ℤ_[3]) := by
  refine CompleteLocal.surjective_of_residueField_of_cotangent (RingHom.id ℤ_[3])
    inferInstance inferInstance ?_ ?_
  · intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := maximalIdeal ℤ_[3]) x
    exact ⟨Ideal.Quotient.mk _ y, ResidueField.map_residue _ y⟩
  · intro y hy
    exact ⟨y, hy, by simp⟩

run_cmd liftTermElabM do
  let env ← getEnv
  -- 1. the declarations of the round are present
  let required : List Name :=
    [`VasiuICM.CompleteLocal.exists_sub_mem_map_mul,
     `VasiuICM.CompleteLocal.maximalIdeal_le_map_of_cotangent,
     `VasiuICM.CompleteLocal.exists_sub_mem_map_of_residue,
     `VasiuICM.CompleteLocal.surjective_of_approximation,
     `VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent,
     `VasiuICM.completeLocalTangentSurjectivityPackage,
     `VasiuICM.completedLocal_equiv_unconditional,
     `VasiuICM.completedLocal_equiv_ofCotangentComparison_unconditional,
     `VasiuICM.completedLocal_equiv_ofLieTangentComparison_unconditional,
     `VasiuICM.completedLocal_equiv_ofKodairaSpencerComparison_unconditional,
     `VasiuICM.completedLocal_equiv_ofTwoTierTensorComparison_unconditional,
     `VasiuICM.local_formallySmooth_of_completedPowerSeries_unconditional]
  for declName in required do
    unless env.contains declName do
      throwError "complete-local regression: `{declName}` is missing"
  let typeUses (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "complete-local regression: `{declName}` is missing"
    unless info.type.getUsedConstants.contains needed do
      throwError "complete-local regression: the type of `{declName}` no longer mentions \
        `{needed}`"
  let typeAvoids (declName : Name) (forbidden : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "complete-local regression: `{declName}` is missing"
    if info.type.getUsedConstants.contains forbidden then
      throwError "complete-local regression: the type of `{declName}` has regained the \
        hypothesis `{forbidden}`"
  let valueUses (declName : Name) (needed : Name) : TermElabM Unit := do
    let some info := env.find? declName
      | throwError "complete-local regression: `{declName}` is missing"
    let some val := (info.value? (allowOpaque := true))
      | throwError "complete-local regression: `{declName}` has no value"
    unless val.getUsedConstants.contains needed do
      throwError "complete-local regression: `{declName}` no longer goes through \
        `{needed}`"
  -- 2. the theorem is unconditional and really is the complete-local statement
  typeAvoids `VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent
    `VasiuICM.CompleteLocalTangentSurjectivityPackage
  for needed in [`IsAdicComplete, `IsHausdorff, `IsLocalRing.maximalIdeal,
      `IsLocalRing.ResidueField.map, `IsLocalHom, `IsNoetherianRing,
      `Function.Surjective] do
    typeUses `VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent needed
  -- 3. the package is proved from that theorem
  typeUses `VasiuICM.completeLocalTangentSurjectivityPackage
    `VasiuICM.CompleteLocalTangentSurjectivityPackage
  valueUses `VasiuICM.completeLocalTangentSurjectivityPackage
    `VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent
  -- 4. the unconditional bridges lost the hypothesis but kept the proved package
  for declName in [`VasiuICM.completedLocal_equiv_unconditional,
      `VasiuICM.completedLocal_equiv_ofCotangentComparison_unconditional,
      `VasiuICM.completedLocal_equiv_ofLieTangentComparison_unconditional,
      `VasiuICM.completedLocal_equiv_ofKodairaSpencerComparison_unconditional,
      `VasiuICM.completedLocal_equiv_ofTwoTierTensorComparison_unconditional,
      `VasiuICM.local_formallySmooth_of_completedPowerSeries_unconditional] do
    typeAvoids declName `VasiuICM.CompleteLocalTangentSurjectivityPackage
    valueUses declName `VasiuICM.completeLocalTangentSurjectivityPackage
  -- the smoothness wrapper still discloses its remaining isolated input
  typeUses `VasiuICM.local_formallySmooth_of_completedPowerSeries_unconditional
    `VasiuICM.CompletedLocalSmoothnessCriterionPackage
  -- 6. no `sorryAx`, no nonstandard axioms
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for declName in required do
    let axioms ← collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "complete-local regression: `{declName}` depends on the nonstandard \
          assumption `{ax}`"

end VasiuICM.CompleteLocalNakayamaGuards
