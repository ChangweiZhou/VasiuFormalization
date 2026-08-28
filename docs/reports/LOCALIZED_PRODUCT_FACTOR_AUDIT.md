# Localized Product-Factor Audit

## Exact étale-away definition

`EtaleAwayFromUniformizer R E π` is defined in `Conditional/CompletedFirstBadStage.lean` as `Algebra.Etale (Localization.Away π) (Localization.Away (algebraMap R E π))`, with the target algebra structure induced by `Localization.awayMap (algebraMap R E) π`.

## Actual raw-stage decomposition and selected index

For `T : RawCompletedTwoGroupStageSystem R V`, the raw stage is `T.SemilocalStage i`. Its actual decomposition is `(T.stageDecomposition i).decomposition : T.SemilocalStage i ≃ₐ[R] (∀ j, (T.stageDecomposition i).Factor j)`. The selected index is `selectedFactorIndex (P := T.stageDecomposition i) (T.stageSection i)`, and the selected completed stage is definitionally that factor.

## External inputs retained

`FiniteProductEtaleFactorPackage` remains the narrow external one-product input. It says only that an étale finite product has étale coordinate factors. The preferred factor theorem `Algebra.Etale.factor_of_pi_equiv` genuinely applies this package at a specified coordinate after transporting the whole algebra to a finite product; it does not equate the whole product with one factor.

`FiniteProductLocalizationPackage` is a second narrow standard input. It states exactly the canonical equivalence between localization of a finite product at a diagonal element and the product of the coordinate localizations, together with its formula on algebra-map elements. It contains no stage, selected index, or étaleness conclusion.

## Why the historical route was insufficient

The old `EtaleAwayFromUniformizer.productFactor` and `.selectedFactor` accepted an equivalence between an entire étale algebra and a single target algebra. They merely transported étaleness across that supplied equivalence; they did not project a coordinate from a finite product and did not use the actual selected index. They are now isolated under `EtaleAwayFromUniformizer.Historical` with explicit compatibility-only docstrings.

No preferred declaration uses those wrappers. The only declaration using historical `productFactor` is the historical `selectedFactor` wrapper itself.
