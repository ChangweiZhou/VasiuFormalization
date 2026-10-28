# M134 — Matched principal-parts pullback and actual boundary comparisons

Arbitrary base change now produces the original principal-parts SHEAF pullback isomorphism, using right exactness of sheaf pullback and the checked original divisor isomorphism. A matched wrapper retains BOTH the unit and projection squares for the SAME divisor and PP isomorphisms. No pushforward/global-section base change is inferred.

On an affine chart containing the whole identity, a divisor frame has nonzero PP class whenever actual global PP is nonzero. Over a field, the checked order-one PP basis supplies nonzero global PP. This is a target-frame statement, not yet the full source-generator fibre comparison.

The actual first Čech cokernel Q=C1/range d0 commutes with arbitrary affine tensor base change, via a D-linear equivalence with literal pure-class pullback readback. Only tensor right exactness is used; Q is not H1, and no flatness of the base change is assumed.

For any actual original PP witness on a cover, boundaryClass=0 is equivalent to an actual global original divisor lift, hence to zero of the existing original derived obstruction. This identifies zero loci, not cohomology groups. The proof glues corrected local lifts using the actual global-sections kernel equivalence.

All five sources checked with fixed Lean 4.28.0 limits; printed axioms only propext, Classical.choice, Quot.sound. Failed intermediate candidates excluded. Remaining: same SOURCE generator fibre nonvanishing, scalar-faithful passage to the localized family over V, actual boundary tensor comparison and application of the flat-map criterion. No relative H0 base change/local freeness or finite proper-family complex claimed.

Predecessor M133 b0fceec9a41eb1bb3bed46fb07770f46362be111; authorized sequential normal-fast-forward publication.
