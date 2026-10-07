# Actual secant chart for the Weierstrass cubic

Checked source: `RequestProject/Vasiu/WeierstrassCubicSecant.lean`.
Source SHA-256: `2c2d686d7eb816bfb68ec0b202322077071da9acb6d88e901685af2efba9c944`.

For an arbitrary commutative ring A and a Weierstrass curve W over A, this constructs the coordinate ring of the secant open by localizing the actual affine-chart tensor product at the difference of its two X coordinates. The secant formulas satisfy the actual cubic equation, descend to a ring homomorphism, and define a morphism to the existing projective cubic. The source includes an open immersion of this domain into the actual relative square and proves that the sum morphism is over Spec A.

No domain, field, discriminant, or supplied group-law hypothesis is added. Invertibility of the coordinate difference is supplied by the localization itself.

## Checked endpoints

- `VasiuICM.WeierstrassCubic.SecantPairRing`
- `VasiuICM.WeierstrassCubic.secantDifference`
- `VasiuICM.WeierstrassCubic.SecantRing`
- `VasiuICM.WeierstrassCubic.secantBaseMap`
- `VasiuICM.WeierstrassCubic.secantLeft`
- `VasiuICM.WeierstrassCubic.secantRight`
- `VasiuICM.WeierstrassCubic.secantLeft_base`
- `VasiuICM.WeierstrassCubic.secantRight_base`
- `VasiuICM.WeierstrassCubic.secantInverse`
- `VasiuICM.WeierstrassCubic.secantInverse_mul_difference`
- `VasiuICM.WeierstrassCubic.secantSlope`
- `VasiuICM.WeierstrassCubic.secantSumX`
- `VasiuICM.WeierstrassCubic.secantSumY`
- `VasiuICM.WeierstrassCubic.secantSum_equation`
- `VasiuICM.WeierstrassCubic.secantSumRingHom`
- `VasiuICM.WeierstrassCubic.secantSumRingHom_X`
- `VasiuICM.WeierstrassCubic.secantSumRingHom_Y`
- `VasiuICM.WeierstrassCubic.secantSumRingHom_base`
- `VasiuICM.WeierstrassCubic.secantSumRingHom_X_formula`
- `VasiuICM.WeierstrassCubic.secantSumRingHom_Y_formula`
- `VasiuICM.WeierstrassCubic.affineChartInclusion`
- `VasiuICM.WeierstrassCubic.affineChartInclusion_isOpenImmersion`
- `VasiuICM.WeierstrassCubic.affineChartInclusion_over`
- `VasiuICM.WeierstrassCubic.secantScheme`
- `VasiuICM.WeierstrassCubic.secantOpenInclusion`
- `VasiuICM.WeierstrassCubic.secantOpenInclusion_isOpenImmersion`
- `VasiuICM.WeierstrassCubic.secantOpenInclusion_fst`
- `VasiuICM.WeierstrassCubic.secantOpenInclusion_snd`
- `VasiuICM.WeierstrassCubic.secantOpenInclusion_over`
- `VasiuICM.WeierstrassCubic.secantSum`
- `VasiuICM.WeierstrassCubic.secantSum_through_chart`
- `VasiuICM.WeierstrassCubic.secantSum_over`
- `VasiuICM.WeierstrassCubic.affineChartInclusion_over_assoc`
- `VasiuICM.WeierstrassCubic.secantOpenInclusion_fst_assoc`
- `VasiuICM.WeierstrassCubic.secantOpenInclusion_snd_assoc`
- `VasiuICM.WeierstrassCubic.secantOpenInclusion_over_assoc`
- `VasiuICM.WeierstrassCubic.secantSum_over_assoc`

## Verification

One named module passed focused verification. Its 37 printed axiom closures are each exactly `propext`, `Classical.choice`, and `Quot.sound`. Four earlier main-source elaboration attempts and one printing-only diagnostic were rejected and retained separately. No result from an error-recovery axiom was accepted. The final successful source contains no placeholder proof.

The ordinary guarded run finished on 2026-10-07 at 03:05:34.437259 UTC: exit 0, 138.57872655 seconds including the input-verification brackets, sampled peak RSS 3,291,381,760 bytes, and a strictly empty owned process group. Receipt SHA-256: `06c0b0e4d47874dbe838f4b3beb48b60c72f379fdd27c73bc00b1e584dfd4e78`.

The actual project import cone comprises four historical modules. The conservative verification bracket checked thirteen historical tuples and the already restored 9,980-module external runtime superset; the nine extra historical modules are explicitly identified in the verification index. Those checks restore and validate existing dependencies, and are not new proof results. No whole-repository build was run.

The usable outputs are an .olean (1,170,936 bytes, SHA-256 `4aa6fe55310cdcfaf6dd7c6e2a6114e56f06b6b3c2fc1e72d2931c2ccfc490a9`) and an .ilean (74,447 bytes, SHA-256 `f246d6ba8838c75929bf991fed2f1d0b75e3e5cbb33a223247595ecb9a1f0507`).

## Remaining mathematical work

This removes the construction of addition on the actual secant open. It does not establish a global multiplication. Tangent and other same-X neighborhoods, infinity coverage, overlap agreement, and gluing remain. Global group identities and comparison with the existing tripling morphism also remain.

The checked recursive 3-power tower does not supply arbitrary prime-to-p cofinality. Intrinsic multiplication-by-N and its finite etale torsion/full-basis schemes must still be connected to the actual family, followed by the all-level producer needed for the requested pre-abelian integral model. The project continues beyond this checkpoint.

## Private preservation

The accepted source, usable artifacts, exact input/guard evidence, and rejected history were independently restored from Library checkpoint `libfile_34ebc95a13ac819198b0507a7e019f77`, version 0. Archive SHA-256: `6d3ccb676a45300fb9b9399cf580ba434850df4b54a52446645ab4f3e01a62eb`; readback receipt SHA-256: `697410a606aad42550a48c4c5349062844e56bec9b4612baff493fe55f6b92bf`. Its pinned predecessor chain is recorded in the archive manifest. The restored selected-file union has 884 files, with 29 retained historical extras and 15 current catalog tuples; these are preservation counts, not a new theorem count.
