# M295 — Actual structural global sections of polynomial projective space are finite

Predecessor: M294, 0bcad611d199e28cd0f189fa9da9835ee3aaf429.

For positive coordinate count and a noetherian commutative base ring, the ACTUAL global sections of polynomial projective space, with the literal structural R-action, are finite. The proof constructs the R-linear restriction into the actual ordered weight-zero H0 kernel, proves injectivity using the coordinate cover, and uses the independently produced finite kernel. It does not assume finiteness of global sections.

Additional checked ingredients: exactness of the literal ordered fixed-weight differential below top and vanishing beyond the chart count; fixed-weight augmentation range equals the actual full Laurent ideal's weight piece; pivot restriction maps the original chart ideal onto the original overlap ideal; literal homogeneous fraction denominator readback; finite middle module in an exact native ModuleCat segment without assuming the right map surjective.

Included immutable checks: PolynomialProjectiveGlobalOrderedLinearV2, PolynomialProjectiveGlobalSectionsFiniteV3, OrderedLaurentMiddleExactnessV1, PartialLaurentHomogeneousAugmentationRangeV1, ProjectiveIdealPivotLaurentGeneratorsV2, ProjectivePivotLaurentDenominatorV2, ModuleCatExactFiniteMiddleV1. All exited zero under unchanged fixed caps; printed axioms only propext, Classical.choice, Quot.sound.

Scope: polynomial projective structure sheaf only, NOT general coherent quotient or proper-family global-section finiteness. The pivot generator theorem consumes an explicit exact chart generator equality; joining the prior arbitrary-universe generator producer remains separate. No finite free resolution is claimed. Proper coherence, descended geometric connectedness and unrestricted-source relative H0/Weierstrass remain open. No global build/audit; CI reported separately.
