# Actual projective coefficient base change: checked tranche

Base commit: `74bdaaec4ad8c109ab10a938506f050ce6a27b93`.

For arbitrary commutative rings A and B in a common universe, a Weierstrass curve W over A and a ring homomorphism f : A →+* B, the actual constructed projective coefficient morphism now satisfies the categorical pullback property:

`IsPullback (projectiveCoefficientMap W f) (structureMorphism (W.map f)) (structureMorphism W) (Spec.map (CommRingCat.ofHom f))`.

The proof first transports the proved affine-equation pushouts through the explicit Y/Z chart-ring isomorphisms. It then computes the inverse image of every coordinate basic open using the actual chart restrictions and coordinate-ratio formulas. These equalities identify the source Y/Z charts with the actual pullbacks of the target charts. The local affine pullbacks therefore assemble across the proved Y/Z cover to the global universal property.

The public theorem assumes no domain, smoothness, discriminant, supplied chart compatibility, inverse-image equality, or pullback witness. The genuine removed obligation is projective coefficient base change for the actual cubic and actual coefficient morphism.

## Public endpoints

- `VasiuICM.WeierstrassCubic.zChartCoefficient_isPushout`
- `VasiuICM.WeierstrassCubicYChart.yChartCoefficient_isPushout`
- `VasiuICM.WeierstrassCubic.projectiveCoefficientMap_preimage_coord`
- `VasiuICM.WeierstrassCubic.projectiveCoefficientMap_preimage_y`
- `VasiuICM.WeierstrassCubic.projectiveCoefficientMap_preimage_z`
- `VasiuICM.WeierstrassCubic.projectiveCoefficient_isPullback`

## Verification

Three new focused named modules passed in four attempts. All six public axiom closures are exactly `propext`, `Classical.choice`, and `Quot.sound`. The [focused index](../verification/projective-base-change-20261006/INDEX.json) records each accepted source, input digest, receipt and genuine `.olean`/`.ilean` artifact hash. The [axiom log](../verification/projective-base-change-20261006/axioms.log) preserves the checked output.

The first global-pullback attempt failed because `fin_cases` could not infer a finite-type instance through the private cover definition. Its error-recovery `sorryAx` was rejected and no artifacts were emitted. The successful repair inserts only `change Fin 2 at i`, matching the actual cover index. Its public statement, imports and remaining proof text are unchanged. Original failed source, controls, receipt and log remain preserved.

All accepted runs checked the pinned 9,980-module external source/artifact/runtime superset before and after Lean and drained under their approved controls. They reused twelve historical project tuples; the pushout, preimage and global-pullback checks respectively qualified seven, eight and ten accepted current project producers. These supersets are validation scopes, not new proof counts. No old accepted theorem was re-elaborated, and no whole-project build or CI acceptance is claimed.

The three private continuation archives have each passed independent byte readback and member-by-member restore verification, including accepted artifacts and the rejected attempt history. Their exact identities and hashes are recorded in the focused index.

## Remaining construction

Actual projective coefficient base change is complete in this published tranche. A subsequent focused check has also proved reducedness/integrality of the actual cubic over domains; its source and evidence are being preserved for a separate checkpoint and are excluded here. Geometric-fibre integrality/connectedness is the next distinct construction. Relative group/multiplication/torsion/full-basis constructions, arbitrary prime-to-p levels and the actual all-level producer still remain. A pure 3-power level tower is not prime-to-p cofinal. The requested pre-abelian integral model is unfinished, and end-to-end work continues.

No CM-reciprocity detour, Va3-interface weakening, placeholder or caller-supplied mathematical conclusion is introduced.
