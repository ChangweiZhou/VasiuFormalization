# Étale multiplication extraction

Prepared 2026-10-09. This is a separate extension of the accepted finiteness tranche; its source manifest and provenance files are unchanged.

## Provenance and license

Donor: https://github.com/anthropics/fermats-last-theorem at commit `6e837e75355538c7f80bab5b956861e86c4eacc2`, copyright 2026 Anthropic, PBC, Apache-2.0. The adjacent `LICENSE` and `NOTICE` apply unchanged.

`RequestProject/Reuse/AnthropicEtaleCriterion.lean` extracts the algebra, ring-homomorphism, and scheme sections of `P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension.lean`, donor blob `5e76da56e428e7677500442a475bb8a20d964b94`. It retains the donor's Kähler differential/H1 cotangent exactness argument and its localization/gluing proof. The umbrella `Mathlib` import and P2M packaging are replaced by explicit dependencies and the `AnthropicEtale` namespace. The donor's local-ring group wrapper is omitted. The newer Orzech bijectivity convenience lemma is expanded as the existing injectivity lemma paired with the supplied surjectivity proof.

`RequestProject/Reuse/AnthropicEtaleAffineUnitNeighborhood.lean` reuses the final unit-cancellation argument in `P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit.lean`. The previously checked extraction already proves every algebraic step over a general commutative ring. This extension supplies an explicit affine open containing the entire identity section, replacing the donor's field-specific construction of that neighborhood. It then applies the already checked generic `formallyUnramified_schemeNsmul_of_forall_sqZero`; that proof is not duplicated.

`RequestProject/Crystalline/InvertibleMultiplicationEtale.lean` is the carrier-preserving integration: it transfers formal unramifiedness through the checked equality with intrinsic `mulByN`, applies the extracted same-relative-dimension smooth criterion, obtains flatness, and base changes to the literal torsion kernel.

## Scope

The generic interface requires a commutative group scheme, a supplied affine unit neighborhood with its over-base equation and range inclusion, smoothness of a fixed relative dimension, and invertibility of the multiplier in the actual base ring. It assumes no multiplication-map flatness, finiteness, isogeny theorem, local-ring condition, or Noetherian condition. Actual geometric witnesses for the universal projective curve are supplied separately.

No regular-local/Tor flatness engine is ported. No Mathlib source is copied into this tranche.

## Validation

The two substantive donor producers passed Lean 4.28.0 in locked session `29362`, check tag `20261009T035847Z`, with the existing runner's ordinary 6500 MB / 180 second bounds:

- `RequestProject.Reuse.AnthropicEtaleCriterion`: exit 0, 5.083 seconds.
- `RequestProject.Reuse.AnthropicEtaleAffineUnitNeighborhood`: exit 0, 2.337 seconds.

The initial integration bridge check omitted chart section variables from its signatures. After adding the explicit include declaration, InvertibleMultiplicationEtale passed in session96083, tag20261009T040130Z,4.45 seconds. Both actual affine chart relative-dimension-one enhancements and the actual projective relative-dimension-one theorem passed in the same tagged sequence. The concrete universal finite-etale/finite-locally-free consumer then passed in session59398, tag20261009T040345Z,5.328 seconds. No separate audit modules were run.
