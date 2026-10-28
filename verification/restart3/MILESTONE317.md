# M317 — Original irreducible proper reduced global sections are finite

For the ORIGINAL irreducible reduced scheme X with proper, locally finitely
presented p : X → Spec R over a noetherian commutative ring R, the literal
p.sectionsAlgebra global-section module is finite over R. The proof produces
the proper surjective projective Chow modification, proves its sections finite,
and uses reduced-target schematic dominance to inject the original sections.
Neither a projective modification nor finite sections of that modification is
an input assumption.

The actual global coordinate-renaming maps are now proved inverse, with exact
compatibility with the original coefficient structure. This gives the actual
finite-section theorem for closed immersions into polynomial projective space
on any finite nonempty small coordinate index, not just Fin N.

Focused Lean 4.28 checks: PolynomialProjectiveRenameIsoV3 7.36 s;
PolynomialProjectiveRenameStructureV2 5.14 s;
FiniteIndexProjectiveClosedImmersionGlobalSectionsV1 8.93 s;
IrreducibleProperReducedGlobalSectionsFiniteV1 8.53 s.
Fixed 180 s / 200000 heartbeats / 20000 synthesis heartbeats / 6500 MB,
serialized. Printed axioms only propext, Classical.choice, Quot.sound.
Failed candidates and compiled artifacts excluded; no global build or CI pass.

Remaining: remove irreducibility using actual reduced components; nonreduced
proper/coherent finiteness, formal-functions or henselian closed-fibre
idempotent effectivity, descended geometric connectedness, and unrestricted-
source relative H0/Weierstrass. Finite global sections alone do NOT prove
fibre base change or idempotent effectivity.
