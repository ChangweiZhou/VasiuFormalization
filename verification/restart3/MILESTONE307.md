# M307 — Actual closed-immersion Γ finiteness and small-coordinate closures

Finite global sections now apply to any ACTUAL closed immersion X into
Proj(MvPolynomial(Fin N,R)), with N>0, noetherian R, and explicit equality of
its composite structure with p. The canonical image isomorphism and actual
structural section map produce the transfer; no image iso or finiteness is
assumed.

Affine finite-presentation schemes now admit the SAME schematic-closure
construction with Fin n chosen in the original polynomial presentation, before
projectivization. Actual closed embeddings into Proj(Option(Fin n)) and all
original structure/readback equalities are retained. Narrow small-coordinate
chart equivalence, projective structure/properness, and schematic-closure
helpers reuse the accepted constructions with independent coefficient universe.

PolynomialCoordinatesToProj is broadened to independent coordinate/base
universes with Scheme(max u v), preserving the same definitions/theorems and
proofs. This is a checked source replacement, not a new assumed comparison.

Eight focused modules checked successfully under unchanged Lean4.28 fixed caps:
180 seconds, 200000 heartbeats, synth20000, 6500 MB, one compiler.
All printed axioms are propext, Classical.choice, Quot.sound.

Open: actual projective coordinate reindexing, global Segre/product embedding,
arbitrary proper coherence, descended geometric connectedness, unrestricted
source relative H0 and Weierstrass. In particular Option(Fin n) is NOT silently
identified with Fin(n+1), nor is Chow product projectivity assumed.
No global audit/build or CI pass claimed.
