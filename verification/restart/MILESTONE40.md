# Rebuilt milestone 40 — original separating parameter, global trace, and all-order MV witnesses

The original abelian curve over an arbitrary field, with its original relative-dimension-one hypothesis, now produces one finite surjective separating parameter map together with the actual global differential sheaf trace and the unchanged original principal-parts Mayer–Vietoris witnesses for every order. The map is chosen once, before all orders. The endpoint adds no supplied map, frame, separability, local lift, affine-cover or H1-vanishing premise.

`OriginalDifferentialSheafTraceOutput` records the actual global sheaf morphism and its canonical generic trace formulas on the original whole charts. `OriginalSeparatingParameterTraceMV` composes that produced output with the checked original parameter/MV producer, preserving the same map and witnesses.

Both named modules passed focused Lean 4.28.0 checks at the fixed 200000/20000 heartbeat limits; printed axioms are propext, Classical.choice and Quot.sound. The necessary original-parameter dependency cone was rematerialized and rechecked after the executor reset, without changing accepted source bytes. These are reconstructed proofs, not recovery claims for the lost 415-source package. No global build or aggregate audit was run.

Remaining gates: original differential overlap residue and chart vanishing, numerical cohomological trace, exact identity-supported residue comparison and the original Mittag–Leffler converse. This milestone asserts none of those conclusions, nor relative H0 base change.
