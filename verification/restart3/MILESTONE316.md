# M316 — Produced projective Chow cover of the original proper scheme

For an ORIGINAL irreducible proper locally-finitely-presented scheme over a
noetherian coefficient ring, the construction now produces a proper surjection
Y→X and an actual closed embedding of Y into its produced projective ambient.
The SAME chart cover, common open, diagonal, projections, and graph closure are
retained. Properness of the original X is explicitly used to make the
actual graph-closure immersion closed; this is not asserted for arbitrary
quasicompact/quasiseparated X.

The ambient has its produced closed polynomial-Proj embedding on a finite
nonempty small coordinate type, with literal base structure equality. No
projective cover, projectivity, or finite-section conclusion is supplied.

Both global forward/inverse coordinate-renaming morphisms and exact chart
readbacks are checked; their inverse identities still await checking.

Focused checks: RenameGluingV2 7.79s; IrreducibleProjectiveChowChartAmbientV1
6.42s; IrreducibleProperProjectiveChowModificationV1 10.63s. Lean4.28 fixed
180s/200000heartbeats/synth20000/6500MB, serialized; axioms only propext,
Classical.choice, Quot.sound. Failed drafts excluded.

Next: global rename inverse/base compatibility and original reduced proper
Gamma-finiteness consumer. Arbitrary coherent pushforward, effectivity,
descended geometric connectedness and unrestricted-source H0/Weierstrass remain
open. No global build/audit or CI pass claimed.
