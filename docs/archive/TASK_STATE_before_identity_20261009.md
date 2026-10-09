# Task state — translation differential compatibility

The actual canonical comparison of two rank-one Kähler pullback maps now commutes with cartesian affine base refinement. Specialization to the original group carrier gives the exact translation-chart compatibility, with Mathlib's pullback associators and equality transports retained.

For arbitrary affine families of points a and b, the actual translation endomorphisms of G × Spec B satisfy the group-law composition identity. Their canonical relative Kähler maps satisfy the corresponding differential cocycle. A further proved comparison transports these maps through the ordinary base-change differential to the original translation comparison. These are constructed equations, with no cocycle, frame or differential isomorphism assumed.

The actual degree-one exterior comparison also sends the original top-form section map to the original Kähler section map. Its proof uses the genuine sheafification unit and counit, and requires no smoothness or chosen frame.

All five included source files passed ordinary Lean 4.28 compilation, with exact current source hashes and successful logs in verification/translation-differentials-20261009/source-manifest.json. The previous 19-source canonical rank-one differential checkpoint remains accepted. Licensed reuse remains pinned to anthropics/fermats-last-theorem at 6e837e75355538c7f80bab5b956861e86c4eacc2; existing Apache-2.0 notices are retained. The new compatibility proofs add no donor source dependency and use no increased compiler bounds or accepted-proof audit.

The next step is to evaluate translation comparison along the identity section, construct the identity-fibre generator over the actual generic field, and glue the compatible frames. A globally glued invariant frame has not yet been proved. Néron group assembly and mapping property, good reduction, full-marking extension, and healthy-regular extension remain open. The finite-level extension-property counterexample is preserved. The original smooth-model-family wrapper still awaits its exact published dependency artifacts.
