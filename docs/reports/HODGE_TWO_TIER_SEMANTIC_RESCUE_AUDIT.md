# Hodge two-tier semantic rescue audit

## Source distinction (§3.1)

The manuscript separates two logically distinct tensor tasks: a low-degree
admissible family controls the integral reductive closure and its degree bound,
whereas a possibly larger rational family identifies the generic Hodge locus.
It also explicitly says in the toric-tensor lemma that there is no assertion
that the degree-two toric tensors cut out the torus as their full stabilizer.

The former `admissibleLieRecovery` field is therefore stronger than the general
source.  `extraTensorInvariant` alone cannot derive full-locus recovery unless
the admissible family already has exact stabilizer.  The old algebra is
logically correct, but applies only to that stronger special case.  The old
structures remain as a compatibility layer and are documented accordingly.

## Corrected boundary

`SeparatedHodgeTensorData` assumes only that the target Lie algebra fixes each
tier.  It places the difficult reverse inclusion on the complete disjoint-union
locus family as `locusNoExtraInfinitesimalSymmetries`; exact full-locus recovery
is then derived by antisymmetry.  `AdmissibilityData` applies only to the
low-degree admissible family.  `IntegrallyReductiveG` remains a source-specific
geometric reductivity property and is not inferred from Lie recovery.

## Proved in Lean

* the target Lie algebra fixes both tensor tiers;
* therefore it fixes the full locus family;
* a one-sided no-extra-symmetries input gives exact full-locus recovery;
* the corrected Hodge tangent/completed-local route uses that derived equality;
* the old strong package maps to the separated package and obtains the same
  derived full-locus recovery;
* an elementary abelian example records that inclusion in an admissible
  stabilizer does not imply equality with that stabilizer.

## Still primitive source-specific geometry

* integral reductivity of the admissible family;
* construction of the actual projector/Killing/toric tensors;
* construction and generic invariance of extra locus-defining tensors;
* proof of `locusNoExtraInfinitesimalSymmetries`;
* the Hodge-locus zero-locus theorem;
* Kodaira–Spencer injectivity;
* slice and theta construction.

## Important nonclaims

* exact Lie recovery does not imply schematic smoothness, flatness, or
  reductivity;
* admissible tensor invariance does not imply exact stabilizer recovery;
* the low-degree family need not equal the complete locus-defining family.

`HodgeSeparatedTensorComparison` is the preferred general source interface.
`HodgeTwoTierTensorComparison` is the strong special case.
