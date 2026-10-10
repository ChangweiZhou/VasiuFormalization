# Actual application boundary after the interface correction

The corrected public endpoint distinguishes the full prime-to-p model from
each finite quotient. These are the exact application obligations, rather
than additional properties to assume of the wrong object.

## Geometry already derivable from the tower

`FullPrimeToPSourceConstruction` derives the actual finite-transition
presentations from the smooth quotient tower and its inverse-limit property.
`FullPrimeToPTowerGeometry` proves flatness of the full model by factoring
through a smooth finite quotient. It also proves full-model surjectivity
from an isomorphism between a sufficiently small quotient and a surjective
finite model. These proofs are unbundled: they do not start with a record
that already assumes the desired full-model properties.

`FullPrimeToPFromFiniteQuotient.ofFiniteQuotientComparison` uses these
results to construct the `FullPrimeToPICM` carrier. Full flatness,
surjectivity and the pro-etale projection are derived. The levelwise
extension theorem remains an explicit input for the specified test class.

For the actual modular source, the intended surjectivity specialization is
precise: `actualBaseLevel` and `actualLevelThree` are definitionally the same
level, and `modularIntegralLevelThreeModel_surjective p hp five_le_p` proves
the finite-model input for p at least 5. `levelThreeIso_over` supplies the
structure-map factorization. Applying the unbundled theorem would remove
the `model_surjective` field from `ActualModularPrimeToPSource` and its
`actualModularPrimeToPICM` constructor. That legacy API migration is still
pending; the generic theorem alone is not a checked modular invocation.

## Full generic comparison

The actual generic fibre is now proved to satisfy the universal property
of the finite generic-fibre tower (`GenericLevelLimit`). The comparison
route therefore needs an independently specified full generic object and
compatible finite projections satisfying the same universal property.
`GenericLevelComparison` constructs the unique comparison isomorphism over
the generic base, compatible with every actual finite generic projection.
`TargetMFromGenericTower` consumes it in the corrected public endpoint.
The independent object must still be constructed and identified with the
intended canonical Shimura tower. The prescribed Hecke action must be
compatible with that identification.

The existing `ModularPrimeToPICM.genericObject` is definitionally the generic
fibre of the integral model. Using it as the independent generic object only
makes the comparison reflexive. It does not establish the canonical-model
identification.

`levelThreeQuotientGenericIso` concerns the finite level-three quotient.
`fullToAdjointGenericHom` projects the full generic fibre to a finite
adjoint generic object; it is not an isomorphism. The legacy
`StandardModularActualPrimeToPProduction` path still asks for a
`fullGenericIso` into that finite object and for finite EP through `hep`.
It cannot supply the corrected endpoint. Those hypotheses must be removed
by migration, not proved for the intended objects.

## Healthy-regular extension

`ActualModularPrimeToPSource.levelwiseExtension` and
`ModularPrimeToPICM.toFull` currently use `smoothTestClass`. The public
corrected interface is parameterized by a test class; that parameterization
does not construct the intended healthy-regular instance or its extension
theorem.

`HealthyRegularTestClass.healthy_of_smooth` includes smooth tests in the
chosen class. This allows restriction of an extension property to smooth
tests. It does not extend a smooth-test theorem to all healthy-regular
tests. The actual broader levelwise extension theorem remains required.
Its finite-level maps must come from a generic map into the full model.
Unrestricted finite-level EP remains refuted.

The finite consequence is only extensible-pair extension and still consumes
the relevant `Va3ExtensiblePairDescent` theorem. The remaining finite
normalization and ambient open-and-closed comparison must be constructed on
the finite quotient with its own generic identification.

Neither these conditional constructions nor the invalid arbitrary downward
pro-etale EP assertion in Remark 3.2.3.1(6) establish a fatal flaw in the main
theorem. M1 and Target M remain open.
