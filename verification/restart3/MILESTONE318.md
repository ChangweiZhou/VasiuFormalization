# M318 — Every original proper reduced scheme has finite global sections

For any original reduced X and proper p : X → Spec R over a noetherian
commutative ring, the literal p.sectionsAlgebra global-section module is
finite. No irreducibility or extra finite-presentation premise remains.
The finite actual vanishing-ideal component family is produced; its components
are proved reduced, and their structural finiteness follows from M317.
Joint-surjectivity injectivity is proved directly by residue-field point
detection, avoiding unnecessary coproduct machinery. Empty schemes are covered.

Also constructed is the actual reduction defined by the original vanishing
ideal of the whole scheme, its proper surjective closed immersion, and the
literal pullback square over any original base change. The proved bijections
on actual global idempotents across closed thickenings transfer restriction
surjectivity from the reduced case. This is a CONDITIONAL reduction of the
remaining effectivity problem, not an effectivity theorem.

Focused checks (Lean 4.28): FiniteJointlySurjectiveReducedSectionsFiniteV2
7.20 s; VanishingIdealSubschemeReducedV4 5.89 s;
ProperReducedGlobalSectionsFiniteV1 8.30 s;
SchemeIdempotentEffectivityClosedThickeningV2 3.49 s;
ActualReductionIdempotentEffectivityV1 6.75 s.
All printed axioms: propext, Classical.choice, Quot.sound only.
Fixed caps: 180 s, 200000 heartbeats, 20000 synthesis heartbeats, 6500 MB;
sole serialized compiler. Exact checked bytes only, failed drafts excluded.

Still open: proper henselian closed-fibre idempotent effectivity even for
reduced X; actual completion/thickening comparison; descended geometric
connectedness; unrestricted-source relative H0/Weierstrass. No arbitrary
coherent pushforward or nonreduced global-section finiteness asserted.
No global audit/build or CI pass claimed.
