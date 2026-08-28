# Hodge two-tier load-bearing rescue audit

## Scope and initial audit

The audited route is:

- `Conditional/TwoTierMixedTensorFamily.lean`
- `Conditional/HodgeTwoTierTensorComparison.lean`
- `Conditional/HodgeRawTensorActionComparison.lean`
- `Conditional/HodgeRawTensorActionCompletedLocal.lean`
- `Bridge.lean`
- `Main.lean`

Before this rescue, `admissibleLieRecovery` and `extraTensorInvariant` were used
to derive `locusLieRecovery`, but the preferred comparison placed `SliceLie`,
its parabolic intersection, and its quotient compatibility directly in the raw
locus stabilizer. Thus `locusLieRecovery` and `targetLie` were not load-bearing
in the completed-local proof. The rescue is incomplete if the final theorem
could still be instantiated after replacing `targetLie` by an unrelated Lie
subalgebra.

## Repaired route

`TwoTierHodgeTensorData.locusLieRecovery` uses exactly
`admissibleLieRecovery`, `extraTensorInvariant`, and the stabilizer-intersection
theorem. `locusLieRecovery_toSubmodule` is then derived by
`congrArg LieSubalgebra.toSubmodule D.locusLieRecovery`; no equality field was
added. The two membership transport theorems are derived from this equality.

`HodgeTwoTierTensorComparison` now places `SliceLie` in
`tensorData.targetLie.toSubmodule`. Its `sliceTransverse`, parabolic
intersection, `lieToAmbientQuotient`, target slice identification, and ambient
compatibility all use that target Lie module.

`toHodgeMixedTensorActionComparison` explicitly names `hLie :=
tensorData.locusLieRecovery_toSubmodule`. It packages the target slice,
identification, complement proof, and ambient compatibility as dependent data,
then transports that package along `hLie.symm` before constructing the raw
one-family comparison. Proof irrelevance is used only inside this dependent
transport; it does not erase the named recovery step or permit an unrelated
`targetLie`.

The exact completed-local path is:

1. `TwoTierHodgeTensorData.locusLieRecovery`
2. `TwoTierHodgeTensorData.locusLieRecovery_toSubmodule`
3. `HodgeTwoTierTensorComparison.toHodgeMixedTensorActionComparison`
4. `HodgeMixedTensorActionComparison.toCotangentMapSurjective`
5. `HodgeCompletedLocalPresentation.completedLocalEquiv_ofMixedTensorActionComparison`
6. `HodgeCompletedLocalPresentation.completedLocalEquiv_ofTwoTierTensorComparison`
7. `VasiuICM.completedLocal_equiv_ofTwoTierTensorComparison` in `Bridge.lean`

`Main.lean` imports `Conditional.HodgeTwoTierTensorComparison`; `Bridge.lean`
exports the final wrapper and accepts no independent stabilizer/target equality.

## Degree-family distinction

`TwoTierHodgeTensorData.AdmissibilityData` and
`admissible_family_degree_bound` apply only to `admissibleFamily`. No degree
bound is imposed on `extraLocusFamily` or `locusFamily`. The admissible family
is used for integral reductivity/Faltings boundedness, while the locus family is
used for tangent equations. The explicit degree-four constructor supplies only
the admissible tier and does not claim to be the entire locus family.

## Final verification and axioms

The direct Lean checks and full build pass, and the forbidden-token scan is
empty. Final `#print axioms` output for each requested declaration is:

- `TwoTierHodgeTensorData.locusLieRecovery`: `[propext, Classical.choice, Quot.sound]`
- `TwoTierHodgeTensorData.locusLieRecovery_toSubmodule`: `[propext, Classical.choice, Quot.sound]`
- `HodgeTwoTierTensorComparison.toHodgeMixedTensorActionComparison`: `[propext, Classical.choice, Quot.sound]`
- `HodgeTwoTierTensorComparison.toCotangentMapSurjective`: `[propext, Classical.choice, Quot.sound]`
- `HodgeCompletedLocalPresentation.completedLocalEquiv_ofTwoTierTensorComparison`: `[propext, Classical.choice, Quot.sound]`
- `completedLocal_equiv_ofTwoTierTensorComparison`: `[propext, Classical.choice, Quot.sound]`
