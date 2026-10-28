# M142 — Actual noetherian universal rank-one obstruction sequence

Over an affine noetherian base, for the actual order-one generator/frame-readback and finite affine cover, both original consecutive boundary quotients are flat. The boundary line and quotient differential are injective after tensoring with every coefficient module, without finite-generation or flatness assumptions on the coefficient module.

The final actual endpoint proves that, after every such tensoring, the boundary line is injective and its image equals the kernel of the descended original Cech differential. The generic final right-exactness lemma is instantiated with the literal original quotient differential, not an assumed relative H1 comparison.

These conclusions use the checked actual field tests, actual unit Cech flatness and noetherian prime devissage. They do not assume reducedness, proper cohomological finiteness or a finite perfect complex. The actual generator/frame inputs are available on the same localized families as the all-order principal-parts bases (M138).

Focused Lean checks use unchanged 180-second / 200,000-heartbeat / 6.5-GB limits; all printed axioms are propext, Classical.choice, Quot.sound. The first module has harmless unused-section-variable warnings for its C2-flat helper; no axioms or missing proofs are introduced.

Open: turn the higher original principal-parts boundaries into positive-divisor H0 finite local freeness and arbitrary base change; globalize the locally produced input data; arbitrary nonnoetherian descent; actual family Weierstrass. This is an actual universal Cech obstruction sequence, not yet a theorem identifying arbitrary derived sheaf H1 or completing positive H0.
