# Actual affine coefficient base change

For arbitrary commutative rings A and B, a ring map f : A →+* B, and a Weierstrass curve W over A, the actual affine coordinate ring of W.map f is now proved to be the pushout of B and the affine coordinate ring of W over A. The canonical quotient map and its coefficient, X-coordinate and Y-coordinate formulas are constructed explicitly.

This closes the affine-chart coefficient-base-change obligation. It is a prerequisite for the actual projective pullback and geometric-fibre comparison. The projective comparison and final pre-abelian integral model remain unfinished; end-to-end work continues.

## Exact public endpoints

The generic [AdjoinRoot helper](../RequestProject/Foundations/AdjoinRootCoefficientPushout.lean) proves:

- `VasiuICM.AlgebraicBaseChange.adjoinRoot_coefficient_isPushout`.

Its inputs are arbitrary commutative rings A/B, f : A →+* B, p : A[X], q : B[X], and the presentation equality q = p.map f. The conclusion is the pushout square formed by f, the two AdjoinRoot coefficient maps and the canonical AdjoinRoot.map. The proof constructs and proves uniqueness of the mediating ring map using AdjoinRoot.lift. No monicity, domain, smoothness or assumed universal property is required.

The [actual affine consumer](../RequestProject/Vasiu/WeierstrassCubicAffineBaseChange.lean) adds these names in `VasiuICM.WeierstrassCubic`:

- `affineCoefficientMap`: the actual quotient map from AffineCoordinateRing W to AffineCoordinateRing (W.map f).
- `affineCoefficientMap_base`: compatibility with the original coefficient maps.
- `affineCoefficientMap_X` and `affineCoefficientMap_Y`: the two concrete coordinates are preserved.
- `affineCoefficient_isPushout`: the square of the actual coefficient and quotient maps is a pushout in CommRingCat.

These inputs require only [CommRing A] and [CommRing B]. The concrete polynomial compatibility is proved by Mathlib's WeierstrassCurve.Affine.map_polynomial; it is not supplied as a geometric conclusion by the caller. The final proof pastes the polynomial coefficient pushout with the proved AdjoinRoot pushout.

## Focused verification

Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 were used.

- Two new named module checks passed on their first attempts, at 19:47:34 and 20:02:24 UTC on 2026-10-06.
- All six named axiom queries returned exactly propext, Classical.choice and Quot.sound.
- Genuine .olean and .ilean outputs were produced and tied to exact source/import/artifact hashes. The consumer validates the accepted helper receipt and tuple before and after its run.
- The conservative 4,338-module external input superset was qualified before and after each check. Its 2,464 package-cache modules and official runtime artifacts were unchanged. This is not a claim that every module in that superset is a direct dependency of each new source.
- The five historical cubic prerequisite tuples remain valid and were reused without recompiling them.
- The helper took 30.12 seconds including input checks (2,861,158,400 B child peak RSS); the consumer took 31.28 seconds (3,283,243,008 B). Both exited zero with strict owned-group drain; no resource bound tripped.
- No whole-project build, broad semantic audit or CI acceptance is claimed.

The [focused index](../verification/affine-base-change-20261006/INDEX.json) and [exact axiom output](../verification/affine-base-change-20261006/axioms.log) record the accepted evidence. The complete named tuples, control/source pins and receipts are preserved in an independently readback-verified private continuation checkpoint anchored to the cubic-domain checkpoint.

## Remaining construction

Next is coefficient transport on the actual Y-chart, compatibility on the overlap, and a glued projective pullback. Coefficient-specialized irreducibility alone does not yet prove a theorem about the actual geometric fibres. Geometric integrality/connectedness, the relative genus-one/group structure, multiplication and torsion/full-basis loci, arbitrary prime-to-p levels and forgetting maps, and the actual all-level producer remain distinct obligations.

The accepted 3-power marked-tripling tower is preserved; its levels are not cofinal among all prime-to-p levels. No CM-reciprocity detour or weakened Va3 interface is introduced. The final pre-abelian integral model is still open.
