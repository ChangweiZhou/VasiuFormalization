# M129 — Exact original field-fibre Čech complex

For any field-valued map to the original base and any original cover, the actual pullback positive-divisor sheaf on the inverse-image cover has a base-linear Čech complex exact at C1. Neither perfectness of the field nor flatness of its map to the base is assumed.

ActualCechH1Exact defines C2 as actual triple-overlap sections and d1 as the literal restricted z_ij+z_jk−z_ik. It proves d1d0=0 and derives exactness at C1 from the actual cover-specific cocycle theorem, using the negative cochain to match the existing d0 sign. CechH1IsoTransport transports solutions through genuine sheaf isomorphisms. OriginalFieldFibreCechH1 supplies the actual original-divisor pullback isomorphism and applies the proved original field theorem on precisely the inverse-image source cover.

Successful fixed-limit Lean 4.28.0 checks: CechH1IsoTransportV1 (2.22 seconds), ActualCechH1ExactV1 (5.24 seconds), OriginalFieldFibreCechH1V2 (33.75 seconds). All printed endpoint axiom sets contain only propext, Classical.choice, Quot.sound; promoted sources exactly match successful candidate bytes.

This is exactness at C1, not d0 surjectivity onto all C1. The original source tensor complex still needs its degree-two chart comparison to transfer this result literally. No finite complex or relative H1 finiteness follows from finite covers or fibre vanishing; those remain independent obligations before arbitrary positive-divisor H0 base change/local freeness. Publication is pending approval; no remote commit is claimed.
