# M118 — Native original-divisor pushforward quasicoherence on every affine base

For every affine S and every n, the actual original identity-divisor pushforward is natively quasicoherent. A generic theorem produces quasicoherence for a sheaf admitting a finite affine framed cover with affine overlaps. The actual original family supplies this cover.

The proof composes the structural map with S.isoSpec, uses the unchanged actual finite cover and M116 localization to obtain the native Spec localization predicate, constructs a genuine global presentation via the canonical fromTildeΓ isomorphism, and restricts that presentation back. Native pushforward composition and the restriction adjunction counit identify the resulting sheaf with the original pushforward. No assumed quasicoherence or family comparison is substituted.

FiniteFramedAffinePushforwardQuasicoherentV3 passed the fixed Lean 4.28.0 check (180 seconds, 200000 heartbeats, 6500 MB, one worker) in 9.85 seconds. Both printed endpoint axiom sets contain only propext, Classical.choice, Quot.sound. Promoted source is byte-identical to the successful immutable candidate.

This removes the literal-Spec restriction from M117, but is not yet a non-affine-base descent theorem. Finite generation, arbitrary nonflat H0 base change, and finite local freeness of expected rank remain open. Publication remains pending approval; no remote change is claimed.
