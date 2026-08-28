# Hodge completed-local core repair audit

This audit records the repaired status of equation (6.4) and Proposition
`prop:completed-local` in `Vasiu_integral_models_streamlined.tex`.

## Genuinely proved

* Cohen/Nakayama surjectivity, conditional on a corrected narrow standard
  package requiring both residue-field surjectivity and cotangent
  surjectivity;
* injectivity of a surjection between domains of equal finite Krull dimension;
* the resulting completed local algebra equivalence
  `HodgeCompletedLocalPresentation.completedLocalEquiv`.

The presentation stores neither surjectivity, injectivity, nor the equivalence.
The actual residue-field map is
`IsLocalRing.ResidueField.map theta.toRingHom`.

## Standard external criterion

`CompletedLocalSmoothnessCriterionPackage` isolates smoothness/formal
smoothness of the original essentially finite-type Noetherian local algebra as
detected from its power-series completion. The project-local completion
predicate is the narrow statement that the candidate completion is
`A`-algebra-equivalent to
`AdicCompletion (IsLocalRing.maximalIdeal A) A`, because pinned Mathlib has no
`IsAdicCompletion` predicate for an arbitrary target.

`HodgeLocalSmoothnessPresentation.formallySmooth` first derives the completed
algebra equivalence and then feeds it to this criterion. It does not transport
ordinary formal smoothness between completions.

## Not claimed

* ordinary `Algebra.FormallySmooth` of the completed power-series ring;
* construction of `theta`;
* tangent-map isomorphism from tensors;
* the Hodge formal-smoothness theorem from admissible tensors;
* crystalline tensors, reductive stabilizers, or normalization arguments.

The old false Cohen/Nakayama interface is gone. The old discrete-completion
formal-smoothness transport survives only under `Historical` with an explicit
warning and is not consumed by `Main.hodge_main`.
