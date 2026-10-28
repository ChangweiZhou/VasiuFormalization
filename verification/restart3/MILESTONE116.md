# M116 — Actual original-divisor sections localize at base functions

Over every affine base S, for every original identity-divisor module O(ne), global sections localize at every function r in Γ(S,top). The localization map is the literal original restriction from the whole carrier to the inverse image of S.basicOpen r, with the original structural Γ(S,top)-actions. No reduced/noetherian assumption, assumed localization, or assumed pushforward quasicoherence is introduced.

The chain first identifies native pullback sections along an open immersion with literal original sections on its image, proving exact appIso scalar transport and the pullback-to-restriction formula. Actual open-basechange image and inverse-appIso equations supply a D-linear image-section equivalence, while a proved coefficient-composition identity supplies compatibility with the original R action and the actual scalar tower. Native localization of the basic-open coefficient ring is verified for the exact appLE algebra used by the tensor comparison.

FiniteFramedBasicOpenLocalization specializes the produced flat H0 comparison to the actual basic-open inclusion, identifies 1 tensor s with the actual restriction, and applies native IsBaseChange/IsLocalizedModule equivalence. OriginalDivisorBasicOpenLocalization supplies the produced finite framed cover of the original family.

All five immutable source candidates passed fixed-limit Lean 4.28.0 checks: 180 seconds, 200000 heartbeats, 6500 MB, one worker. Their printed endpoint axiom sets contain only propext, Classical.choice, and Quot.sound; sources match successful candidate bytes.

This is actual section localization over Γ(S,top). Native pushforward quasicoherence, proper cohomological finiteness, arbitrary nonflat H0 base change, and finite local freeness remain separate obligations at this milestone. No such conclusion is inferred merely from localization or properness.
