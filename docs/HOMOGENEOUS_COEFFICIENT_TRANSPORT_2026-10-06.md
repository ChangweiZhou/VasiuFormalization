# Actual coefficient transport through homogeneous charts

The actual Weierstrass quotient now has coefficient transport preserving coordinates and degrees, commuting with both affine dehomogenizations, and extending to homogeneous localizations compatibly with product-chart transitions. These constructions agree with the original coefficient maps; no desired transport or naturality square is supplied by the caller.

This closes the ring-level transport and transition-coherence prerequisites. Concrete Z/Y scheme charts, overlap gluing, inverse-image comparison and the actual projective pullback remain to be assembled. End-to-end construction continues.

## Exact public endpoints

The [homogeneous quotient module](../RequestProject/Vasiu/WeierstrassCubicCoefficientMap.lean) provides six names in `VasiuICM.WeierstrassCubic`:

- `coordinateCoefficientMap`: the actual quotient ring map induced by f.
- `coordinateCoefficientMap_quotientMap`: its value on any polynomial representative.
- `coordinateCoefficientMap_constant`: its value on original coefficients.
- `coordinateCoefficientMap_coord`: preservation of each homogeneous coordinate.
- `coordinateCoefficientMap_z`: preservation of Z.
- `coordinateCoefficientMap_mem_degree`: preservation of every homogeneous component.

The actual cubic relation descends through Ideal.quotientMap. Homogeneous polynomial representatives give the degree proof via MvPolynomial.IsHomogeneous.map.

The [dehomogenization module](../RequestProject/Vasiu/WeierstrassCubicCoefficientNaturality.lean) proves:

- `VasiuICM.WeierstrassCubic.dehomCubic_coefficient`: affineCoefficientMap W f composed with dehomCubic W equals dehomCubic (W.map f) composed with coordinateCoefficientMap W f.
- `VasiuICM.WeierstrassCubicYChart.dehomYCubic_coefficient`: the corresponding actual Y-chart equality.

These follow from polynomial ring-hom extensionality, the checked coefficient/coordinate formulas and quotient surjectivity.

The [localization module](../RequestProject/Vasiu/WeierstrassCubicCoefficientLocalization.lean) adds four names in `VasiuICM.WeierstrassCubic`:

- `coefficientAway`: the actual map on degree-zero homogeneous localizations, constructed with HomogeneousLocalization.map.
- `coefficientAway_mk`: the formula on homogeneous fractions with power denominators.
- `coefficientAway_fromZeroRingHom`: compatibility with the original base ring through degreeZeroEquiv.
- `coefficientAway_comp_awayMap`: compatibility with the actual transition maps to product denominators.

All results work over arbitrary commutative coefficient rings, a ring map f, and W. The general localization constructor uses only the structural equality saying where the source denominator maps. The transition theorem similarly identifies the images of its two factors and assumes the required factor is homogeneous; the commutative square is proved from the explicit fraction formulas. No domain, injectivity, flatness, smoothness, caller-supplied commutative square or geometric conclusion is assumed.

## Focused verification

Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 were used.

- Three new named modules passed, at 20:57:16, 21:29:25 and 21:44:45 UTC on 2026-10-06.
- All twelve public axiom queries returned exactly propext, Classical.choice and Quot.sound.
- Homogeneous transport and localization passed on their first attempts. Naturality passed after one rejected elaboration attempt: two private simp lists needed eval₂Hom_X' instead of the unrelated eval₂Hom_X. Public statements, imports and query order stayed unchanged; the failed source, receipt and error-recovery output remain separate.
- The two thin checks qualified the existing conservative 4,338-module external input superset before and after. Naturality qualified the full 9,980-module external/toolchain cone and ten historical plus four current accepted project tuples. Exact hashes, first-root resolution and complete companion identities matched.
- Genuine .olean/.ilean artifacts were produced. Including input checks, homogeneous transport took 40.78 seconds (3,181,989,888 B peak RSS), accepted naturality 123.22 seconds (5,906,141,184 B), and localization 34.86 seconds (3,236,270,080 B). All accepted children exited zero and fully drained; no bound tripped.
- No earlier accepted endpoint was recompiled. No whole-project build, broad semantic audit or CI acceptance is claimed.

The [focused index](../verification/coefficient-transport-20261006/INDEX.json) and [exact axiom output](../verification/coefficient-transport-20261006/axioms.log) identify the accepted tuples. Independent private readbacks preserve the sources, artifacts, receipts, control/input pins and inherited chain. The earlier inherited-file bookkeeping correction is retained without altering its immutable proof archive.

## Remaining construction

Next specialize the localization maps to the original Z/Y charts, prove their base/ratio and affine-comparison formulas, then glue the actual projective coefficient morphism using the existing two-chart cover. Its inverse images of the original opens must still be identified before local affine pullbacks establish the global projective pullback.

Actual geometric-fibre integrality/connectedness, intrinsic relative genus-one/group structure, multiplication/torsion/full-basis loci, arbitrary prime-to-p levels and forgetting maps, and the actual all-level producer remain unfinished. The accepted 3-power marked-lift tower is not cofinal among all prime-to-p levels. No CM-reciprocity detour or weakened Va3 interface is introduced. The final pre-abelian integral model remains open.
