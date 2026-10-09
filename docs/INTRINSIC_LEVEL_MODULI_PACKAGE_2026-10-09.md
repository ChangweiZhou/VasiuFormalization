# Actual intrinsic fixed-level moduli package

The genuine intrinsic Drinfeld-basis functor now supplies the existing `LevelModuliDatum` and `LevelModuliPackageAbs` interfaces. Its points are literal pairs of sections satisfying the actual divisor condition. Base change preserves that condition by the checked graph-product/torsion-ideal base-change theorem, and the identity and composition laws are proved.

`CommGroupSchemeOver.exists_finite_drinfeldLevelModuliPackage` derives the finite representing package from the previously constructed finite algebra and unique classification. `StandardModularUniversalProjectiveCurve.exists_finite_universalDrinfeldLevelModuliPackage` applies it to the original universal abelian scheme for every invertible level n ≥ 2, with its actual universal j-invariant as the distinguished coordinate. No representer or transport is assumed.

This is the fixed-level input required by the earlier `Concrete/LevelModuliTower.lean` machinery. Its construction of transition algebra maps, composition laws, uniqueness of packages and the inverse limit can be reused once the genuine varying-level forgetful maps have been proved. This checkpoint does not assert those maps or a completed varying-level tower.

## Validation

The existing level-moduli interface was materialized with targeted imports and its declarations preserved. It and the three new producers passed in session51165: 1.773s, 5.240s, 4.723s and 4.984s. Logs and source hashes are stored under `verification/intrinsic-level-moduli-package-20261009`. Accepted representability and earlier audit results were reused.

## Next mathematical gap

For m dividing n, prove that scaling a genuine n-basis by n/m preserves the m-basis divisor condition. Finite étale torsion alone does not supply this for an arbitrary relative group; the actual curve's Cartier-divisor or split-kernel structure must be used. Flatness/étaleness/nonemptiness of the representing algebra, general kernel rank, pairings, nonunit torsion and healthy-regular extension remain separate open obligations.
