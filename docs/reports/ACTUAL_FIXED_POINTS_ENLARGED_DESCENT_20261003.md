# Fixed-algebra complex points and enlarged-level descent

Scope: the descended source uses the cover HodgeDomain with the GL2 x Gm
rational action pulled back through the actual toCover projection. Its
isomorphism with the production G2 Hodge conjugacy-class domain, including
action compatibility, has not been proved or assumed. Enlarged-map bijectivity,
canonical scheme comparison and final output remain open.

The production record specifies the target group and Deligne morphism, but
CanonicalModelComplexIndex.hodgeDomain is supplied independently. No existing
construction ties that field to the target conjugacy orbit. The concrete cover
carrier is the matrix orbit of h(i); identifying it with the full conjugacy
orbit of the specific standard h also requires a proof from its coordinate
formula. Evaluation at i is not claimed to determine arbitrary Deligne-torus
morphisms. These representation and action comparisons remain obligations.

The actual coordinate-ring projection to its fixed algebra now has two proved
properties on complex points. Equal restrictions are equivalent to equality
or composition with the actual deck involution. Every fixed-algebra complex
point lifts. The fibre theorem uses the checked span by 1,C and fixed C squared;
the lifting theorem uses the actual finite faithfully-flat cover, nonzero
complex base change, and a maximal quotient embedded into algebraically closed
C. Neither orbit fibres nor surjectivity are supplied as input assumptions.

The descended map has the exact domain
`AdelicDoubleQuotient ModularCurveToricTarget.group ambientHodgeDomain
(enlargedLevel p hp hp5)` and codomain
`StandardModularIntegralAdjointQuotient.adjointSubalgebra ℚ →ₐ[ℚ] ℂ`.
The group is the existing represented GL2 x Gm; the level is the existing
correctedCompactOpen. The toric factor is retained. `ambientHodgeDomain` is
explicitly the cover HodgeDomain with rational action pulled back through the
represented toCover projection. Its identification with the production target
datum's Hodge conjugacy-class domain has not been proved.

On representatives, the map restricts the transported principal-level cover
classifier along the actual fixed-algebra inclusion. Rational-left invariance
and correctedCompactOpen's proved two-coset description establish descent.
The existing deckLift is handled by its actual cover projection and the checked
D-to-S marking transport. `enlargedFixedPointMap_mk` records the actual
representative projection square.

All three new leaves passed focused checks with exact source/import/artifact
matches. Their seven printed axiom closures use only propext, Classical.choice,
and Quot.sound. The orbit-fibre leaf has one unused-simp warning; the lifting
and descent leaves have none. The one additional existing prerequisite,
CorrectedCompactOpen, also passed. Failed lifting attempts are preserved
privately and excluded from accepted evidence. No full build or CI run was run.

Surjectivity here belongs to the fixed-algebra projection. Bijectivity or even
surjectivity of the enlarged-level descended map is not asserted in this round.
The principal-period equivalence and actual toric class-set comparison remain
inputs to that next proof. A complex-point equivalence alone would still not
supply the canonical generic scheme isomorphism, production-domain comparison,
reflex-prime transport, or level-sensitive replacement of the old boundary.
The live sourceComponent_smooth premise, fixed-level P/J actions and legacy
finite-quotient EP interface T remain unresolved. No source-input count, S2,
K-CERT, final O, M1, or Target M gate closes here.
