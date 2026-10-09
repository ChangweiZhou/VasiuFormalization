# Intrinsic tripling and its scheme-theoretic kernel

The checked theorem `projectiveMultiplicationBy_three_eq_tripling` identifies genuine multiplication by three on the constructed projective commutative group scheme with the existing explicit degree-nine morphism. Its coefficients are `a1, 0, a3, 0, 0`; the base is an arbitrary commutative ring, the curve is elliptic, and `a3^3 * (a1^3 - 27*a3)` and `3` are units. Characteristic two and nonreduced bases are allowed.

The proof constructs the actual tangent and secant maps on the localization at the tangent and third-division denominators. It reuses the earlier polynomial certificates. Regularity of those denominators gives scheme-theoretic dominance, and separatedness extends equality to the original curve.

`intrinsicThreeTorsionZeroFibreIso` then identifies the actual intrinsic kernel with the existing explicit tripling zero fibre. The accompanying theorems preserve the projection to the original coefficient base and the inclusion into the original cubic; `intrinsicThreeTorsionZeroFibreOverIso` packages the base compatibility.

The restored homogeneous negation API also repairs old explicit-tripling imports while retaining the newer affine/Y negation declarations. All nine new or changed producers compiled under Lean 4.28.0. The final bridge completed with exit zero in 10.156 seconds. Compiler logs and source identities are in `verification/intrinsic-tripling-20261009/`.

Finite-flat rank nine and the universal rational level-three presentation are the next consumers. Their scheme consequences are not claimed in this checkpoint. Compatibility with the independently assigned split group law, full-level moduli/towers, and the required healthy-regular extension remain open.
