# Chosen principal-localization pushout

`VasiuICM.WeierstrassCubic.chosenLocalizationAwayProduct_isPushout` compiled with Lean 4.28.0 on 2026-10-08. Its single focused axiom query returned exactly `propext`, `Classical.choice` and `Quot.sound`.

The theorem constructs the categorical pushout for arbitrary chosen localizations of a commutative ring away from `x`, `y` and `x * y`, using the supplied restriction maps and their pointwise base compatibility equations. The proof builds the universal lift and proves both factorization equations and uniqueness. This removes the need to identify the actual overlap rings with one fixed concrete localization model.

Actual tangent/secant chart specializations are the next step. No chart-cover, global addition, group-law, arbitrary-level or all-level pre-abelian-model result is claimed here.

The log is the actual successful Lean output. `result.json` records the checked source hash and the published source hash; their only difference is removal of an obsolete source-only comment. Existing checked results remain accepted.
