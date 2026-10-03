# Point equivalence for the explicitly defined enlarged quotient

Scope: the source is the existing GL2 x Gm group at correctedCompactOpen, with
cover HodgeDomain carrying the rational action pulled back through toCover.
Its identification with the production target Hodge-morphism conjugacy-class
domain, including action compatibility, remains unproved. This result also
does not identify an arbitrary CanonicalModelComplexIndex.hodgeDomain field.
Canonical scheme comparison, production-domain construction, reflex-prime
transport and final output remain open.

The previously constructed enlargedFixedPointMap is now proved surjective and
injective for that exact source. Surjectivity uses the actual fixed-algebra
point lift, existing principal-period section, proved marking equivalence, and
actual direct-product representatives with toric coordinate one. Injectivity
uses the existing rational-times-level decomposition of the toric class set
to lift cover relations into the ambient group. Equal fixed-algebra values
give the actual two deck possibilities, and the existing deckLift lies in the
actual enlarged subgroup. No orbit condition or desired equivalence is an
input assumption. enlargedFixedPointEquiv is built from this proved bijection
and has the already constructed descended map as its forward map.

The surjectivity leaf passed at 2026-10-03 10:24:21 UTC; the equivalence leaf
passed at 10:34:44 UTC. Their four printed axiom closures are exactly propext,
Classical.choice and Quot.sound, with no warnings. All 13 principal-period and
three toric prerequisites passed focused checks without source changes. The
first equivalence attempt had two target-group type-annotation failures;
those failed logs remain private and are excluded from accepted evidence.
No whole-project build or GitHub CI run was run.

The domain comparison cannot be supplied as an arbitrary field. Determination
by h(i) is valid only within the conjugacy orbit of the exact standard h, using
its fixed linear coordinate formula and fixed central toric component; it is
false for arbitrary Deligne-torus morphisms. That represented-orbit comparison
remains a separate proof task. Even after it, a complex-point equivalence alone
would not establish a canonical scheme isomorphism or repair the level-erasing
production boundary. Existing sourceComponent_smooth, legacy fixed-level P/J,
finite-quotient EP interface T, and broad-module limitations remain open.
No source-input count, S2, K-CERT, final O, M1 or Target M gate closes here.
