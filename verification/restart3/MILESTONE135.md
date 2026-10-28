# M135 — One actual source generator remains nonzero on every field fibre

For each base point of an original family over Spec R, an affine neighborhood V and one coefficient-selected original order-one principal part z are produced. Under every field map landing in V, the literal pullback of this SAME source section is nonzero after the matched original PP isomorphism. Both unit and projection squares are retained for the same divisor/PP isomorphisms. No target generator is independently chosen and no PP global base-change theorem is assumed.

The source is then genuinely localized: B=A.baseChange V.ι over V.toScheme, with a produced GLOBAL principal part zB, an affine chart containing the whole identity, and a divisor frame whose projection is the literal restriction of zB. The same global zB remains nonzero under every field map into V.toScheme. This avoids iterated-base-change coherence and keeps the coefficient ring Γ(V.toScheme,top), rather than silently replacing Γ(S,V) by Γ(S,top).

This does not yet transport a full global PP basis to the localized family, nor identify the original boundary-line tensor map with the corresponding field witness. Those comparisons and the application of the checked flat-map criterion remain open. No relative positive H0 base change/local freeness is asserted.

Both immutable probes passed fixed Lean 4.28.0 limits; all printed axioms are propext, Classical.choice, Quot.sound. Affineness of the actual pulled chart uses explicit MorphismProperty.pullback_fst. Top-open transport and restriction compatibility are proved, including explicit containment proof.

Predecessor M134 098ddc0f7f41ae0f1bb2a793e5a2d4bc7a41f48a; approved sequential normal-fast-forward publication.
