# M120 — Actual pushforward tensor rank at flat field points

For every affine base S, a flat map g: Spec K → S, and n ≥ 0, the literal tensor product of original pushforward-top sections of O((n+1)e) with Γ(Spec K,top) has dimension n+1 over Γ(Spec K,top). The coefficient algebra is the actual g.appLE structural map.

The proof joins the produced original-divisor flat pushforward comparison (including its actual divisor isomorphism and pure-tensor formula) with the original field-fibre positive dimension theorem. No arbitrary fibre-comparison hypothesis is inserted.

OriginalFlatFieldPushforwardRankV2 passed the fixed Lean 4.28.0 check in 10.48 seconds, with only propext, Classical.choice, Quot.sound. The V1 attempt was a missing-olean import failure, not a successful check; only the successful V2 receipt is included. Named dependency oleans were then produced under the same sole compiler and fixed limits. Source exactly matches the successful immutable candidate.

The flatness hypothesis is essential to this milestone. General residue-field maps need not be flat. Arbitrary nonflat base change, finite generation over nonreduced bases, and finite local freeness of expected rank remain open. Publication remains pending approval; no remote commit is claimed.
