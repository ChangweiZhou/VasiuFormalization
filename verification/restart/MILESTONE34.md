# Rebuilt Vasiu milestone 34 — actual affine local-Hom lift and normalization

Parent remote milestone: 6e609f478f0c423b686f25c084c19e32db6a26d8.

An original affine-open section-linear map now lifts, using only the actual source counit isomorphism, to a module morphism on the literal Spec chart and descends along the canonical affine isomorphism to the original open subscheme. Its action on original sections is proved equal to the supplied section map. No replacement differential sheaf or target quasi-coherence premise is introduced.

The original-section action of ANY actual restricted module morphism is constructed from native restriction-adjunction units and proved natural on subordinate opens. A separate small localization uniqueness lemma proves equality into a field module from equality before localization and a nonzero denominator; it does not incorrectly identify the full function-field module as localization at a single element.

All four named finals passed focused Lean 4.28 checks under unchanged limits. Printed axioms are contained in propext, Classical.choice, Quot.sound. No aggregate or CI pass is asserted. These are rebuilt checked sources.

Remaining: attach the actual chart trace to the local-Hom lift, extend its generic formula to all overlap sections, prove compatibility with genuine affine source faithfulness, and glue. The generic gluing candidate and actual trace-Hom wrapper are not included and are not claimed checked here.
