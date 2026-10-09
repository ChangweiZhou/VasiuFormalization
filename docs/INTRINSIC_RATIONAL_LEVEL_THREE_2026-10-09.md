# The rational level-three presentation is the actual intrinsic kernel

`StandardModularIntrinsicThreeTorsion.intrinsicThreeTorsionIso` identifies the genuine kernel of multiplication by three on the original universal projective curve over the rational level-three coefficient ring with the existing split torsion scheme. Its base compatibility is proved and packaged as `intrinsicThreeTorsionOverIso`.

The coordinate comparison retains the literal X, Y and coefficient maps through the existing affine quotient equivalence. The generic affine-section addition adapters also now compile: a unit secant denominator and the two cleared chord identities give the actual global sum; the analogous tangent certificates give the actual double; opposite affine coordinates sum to the genuine zero section. These statements hold over arbitrary commutative coefficient rings.

This checkpoint establishes the rational underlying-scheme isomorphism over the base. Compatibility with the assigned constant F₃² group law is still being assembled from the existing coefficient-ring addition table and these new section adapters; it is not claimed here.

The old split-algebra file now imports its explicit dependencies instead of all of Mathlib. Its mathematical declarations and proof bodies are unchanged, and the corrected import version compiled in 16.417 seconds within the existing memory limit. The new sources and actual successful logs are retained under `verification/intrinsic-rational-level-three-20261009/`.
