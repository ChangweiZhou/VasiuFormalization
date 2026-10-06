# Actual Y-chart coefficient base change

The original Y-chart affine coordinate ring of the full Weierstrass cubic now commutes with arbitrary coefficient base change. Its canonical coefficient map preserves U = X/Y and V = Z/Y, and its square with the original coefficient maps is proved to be a pushout in CommRingCat.

Together with the preceding Z-affine result, both concrete chart-ring pushouts are now checked. The actual projective pullback still requires compatible localization maps, overlap transport, gluing and identification of the pulled-back opens. End-to-end work continues.

## Exact endpoints and hypotheses

All six names below are in `VasiuICM.WeierstrassCubicYChart`, in [WeierstrassCubicYAffineBaseChange.lean](../RequestProject/Vasiu/WeierstrassCubicYAffineBaseChange.lean):

- `map_yPolynomial`: the original full Y-chart equation respects the coefficient map.
- `yAffineCoefficientMap`: the actual map from YAffineRing W to YAffineRing (W.map f).
- `yAffineCoefficientMap_base`: compatibility with the original coefficient maps.
- `yAffineCoefficientMap_U` and `yAffineCoefficientMap_V`: preservation of the original U and V generators.
- `yAffineCoefficient_isPushout`: the actual coefficient/quotient square is a ring pushout.

Inputs are arbitrary commutative rings A and B, a ring map f : A →+* B, and a Weierstrass curve W over A. All five Weierstrass coefficients are retained. No monicity, domain, flatness, smoothness or caller-supplied pushout assumption is needed. The result uses the original YAffineRing definition, whose relation is obtained by setting Y = 1 in the homogeneous cubic.

The polynomial identity is proved by direct coefficient transport. The map and coordinate formulas use AdjoinRoot.map on the definitionally identical quotient. The final pushout follows by pasting the polynomial coefficient square with the previously checked explicit AdjoinRoot pushout.

## Focused verification

The new named module passed on its first attempt at **2026-10-06 20:42:34 UTC**, using Lean **4.28.0** and Mathlib **8f9d9cff6bd728b17a24e163c9402775d9e6a365**.

- One new named module and six named axiom queries passed. Every closure is exactly propext, Classical.choice and Quot.sound.
- Five additional unchanged historical modules were restored from exact accepted source/input/artifact tuples; all ten historical project tuples and the accepted AdjoinRoot helper were validated.
- The full 9,980-module external/toolchain import cone was qualified before and after the check: 107,940 source/artifact files, including 97,960 artifacts, totaling 7,766,501,532 bytes. Exact hashes, first-root resolution, complete companion sets and identities matched.
- Genuine .olean and .ilean files were produced and tied to the source and import pins. The complete guarded run took 133.31 seconds including input qualification, with 5,610,913,792 bytes child peak RSS. The child exited zero and its owned process group drained; no bound tripped.
- No prior accepted proof was recompiled, and no whole-project build or CI acceptance is claimed.

See the [focused verification index](../verification/ychart-base-change-20261006/INDEX.json) and [exact axiom output](../verification/ychart-base-change-20261006/axioms.log). The new tuple, restored dependencies and full input-index/control evidence are preserved in an independently readback-verified private continuation checkpoint anchored to the affine/cubic chain.

## Remaining construction

Next is the actual coefficient map on the homogeneous quotient, its degree preservation and dehomogenization naturality. Homogeneous localization maps must commute with chart transitions before they define the global projective morphism. The affine pushouts then yield local pullbacks, but identifying the actual inverse images of the Y/Z opens is still needed to conclude the projective square is cartesian.

Actual geometric-fibre integrality/connectedness, the intrinsic relative genus-one/group structure, multiplication/torsion/full-basis loci, arbitrary prime-to-p levels and forgetting maps, and the actual all-level producer remain open. The accepted 3-power marked-lift tower is preserved; its levels are not cofinal among all prime-to-p levels. No CM-reciprocity detour or weakened Va3 interface is introduced. The final pre-abelian integral model is unfinished.
