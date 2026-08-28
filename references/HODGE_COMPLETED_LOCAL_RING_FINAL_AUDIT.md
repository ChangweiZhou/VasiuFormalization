# Final audit: repaired Hodge completed-local-ring core

## Proved in Lean

* A surjective homomorphism between domains of equal finite Krull dimension is
  injective (`RingHom.injective_of_surjective_of_ringKrullDim_eq`).
* The corresponding algebra homomorphism is an algebra equivalence
  (`AlgEquiv.ofSurjectiveOfRingKrullDimEq`).
* A `HodgeCompletedLocalPresentation` derives `theta_surjective` only through
  the corrected standard package, requiring both residue-field and cotangent
  surjectivity.
* It then derives `theta_injective` and the genuine `completedLocalEquiv`.

## Standard external inputs

* `CompleteLocalTangentSurjectivityPackage` is the narrow Cohen/Nakayama input:
  a local map of complete Noetherian local rings, surjective on residue fields
  and cotangent spaces, is surjective. Cotangent surjectivity alone is false as
  a sufficient hypothesis, as shown by any proper field extension.
* `CompletedLocalSmoothnessCriterionPackage` is the narrow completed-local
  criterion: an original Noetherian local algebra essentially of finite type is
  formally smooth when its completion is identified with a finite-variable
  power-series algebra. This conclusion concerns the original local algebra.

## Not claimed

* ordinary `Algebra.FormallySmooth` of a completed power-series ring;
* construction of `theta`;
* integral crystalline tensors or a reductive stabilizer;
* the tangent-map isomorphism from those tensors;
* the Hodge formal-smoothness theorem from admissible tensors.

The old transport of ordinary formal smoothness between equivalent completed
rings is retained only as `Historical.completedLocal_formallySmooth` and has no
production use.
