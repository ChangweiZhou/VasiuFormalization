# Intrinsic finite Drinfeld-basis representation

The actual universal abelian scheme now has a finite algebra representing its genuine intrinsic Drinfeld bases. For every commutative base ring R and level n ≥ 2 that is a unit in the original CoordinateRing R, Lean constructs a finite CoordinateRing R-algebra C and a universal pair of sections. For every CoordinateRing R-algebra T, a pair is a Drinfeld basis if and only if it is pulled back from that universal pair by a unique algebra map C → T.

The condition uses the actual group law, the literal intrinsic multiplication kernel and the product of the graphs of its linear combinations. The representing algebra is constructed as the closed condition inside the pair of actual torsion kernels; it is not supplied as a hypothesis.

## Checked endpoints

- `VasiuICM.StandardModularUniversalProjectiveCurve.universalAbelianScheme_exists_moduleFinite_represents_isDrinfeldBasisOver` supplies the finite algebra for the original universal curve, using its proved relative dimension one and unit-n finite étale torsion.
- `VasiuICM.CommGroupSchemeOver.exists_moduleFinite_represents_isDrinfeldBasisOver` supplies the actual-carrier bridge for separated smooth relative dimension-one commutative group schemes with finite, flat, locally finitely presented intrinsic kernel.
- `GoodReductionJacobian.RelativeGroupLaw.exists_moduleFinite_represents_isDrinfeldBasisOver_of_two_le` constructs the generic finite algebra and proves its unique algebra-map classification.

The licensed divisor/equalizer argument is selectively adapted from Anthropic's `fermats-last-theorem` at commit `6e837e75355538c7f80bab5b956861e86c4eacc2` (Apache-2.0). Existing donor LICENSE/NOTICE are preserved. Its required compatibility slice is documented in `RequestProject/Reuse/Anthropic/DRINFELD_EXTRACTION.md`.

## Validation

Seven new Lean producers passed with the existing Lean4.28 runner. Captured checks: Localization23.564s; Product14.708s; GraphDivisor2.298s; BasisEqualizer2.814s; generic Representation4.630s; intrinsic Representation4.437s; universal consumer5.330s. Exact source hashes, logs and terminal associations are in `verification/intrinsic-basis-representation-20261009/source-manifest.json`. Temporary progress-writing commands were removed after success, with exact removal diffs and hashes; mathematical declarations were unchanged. Accepted earlier producers and audits were reused.

## Remaining scope

This proves finite representability and universal classification. Flatness, étaleness and nonemptiness of this representing algebra are not yet proved. General intrinsic kernel rank n², compatibility of levels and tower transitions, pairings, nonunit residue-characteristic torsion, and healthy-regular extension remain open. The next integration connects this actual basis functor and representer to the existing level-moduli package and tower interfaces.
