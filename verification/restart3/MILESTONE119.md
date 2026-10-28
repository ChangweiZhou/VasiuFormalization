# M119 — Actual original-divisor pushforward quasicoherence on arbitrary bases

For every base scheme S and every n, the native pushforward of the original identity-divisor module O(ne) is quasicoherent. No reducedness, noetherianity, or field hypothesis is assumed.

OpenPushforwardRestriction constructs the actual sheaf-level pushforward/restriction and pushforward/pullback isomorphisms on a cartesian open-immersion square. Its scalar equation holds on every open; its maps are literal equality-open restrictions. AffinePushforwardPresentation exposes the genuine (not finite) global presentation already constructed over affine bases. OriginalDivisorGlobalPushforwardQuasicoherent transports those presentations to the native over site, supplies actual basechanged original families on every affine base open, composes the open comparison with the checked original-divisor pullback isomorphism, and assembles native QuasicoherentData on the affine cover.

Successful immutable candidates: OpenPushforwardRestrictionV8 (11.24 seconds), AffinePushforwardPresentationV1 (7.31 seconds), OriginalDivisorGlobalPushforwardQuasicoherentV1 (19.77 seconds). Fixed Lean 4.28.0 limits: 180 seconds, 200000 heartbeats, 6500 MB, one worker. All printed endpoint axiom sets contain only propext, Classical.choice, Quot.sound; promoted sources exactly match successful candidate bytes.

These are unrestricted presentations, not finite presentations. Finite generation over nonreduced bases, arbitrary nonflat H0 base change, and finite local freeness of expected rank remain open. Quasicoherence alone proves none of them. Publication remains pending approval, and no remote commit is claimed.
