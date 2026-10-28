# M155 — Produced original local source-of-base-change tensor comparison

For the ORIGINAL positive-divisor pushforward over a noetherian affine source, every point and positive order has an affine neighborhood W such that, for EVERY scheme T and morphism g:T→W, the actual restricted pushforward M has a canonical section comparison Γ(T)⊗Γ(W)Γ(M,top) ≃ Γ(g*M,top), with the literal pure formula d⊗s ↦ d·pullback(s).

No local generator, section basis, free-sheaf isomorphism or tensor comparison is supplied as a premise. The proof internally consumes M151's produced original local sheaf trivialization and M153's actual finite-free tensor comparison. The target need be neither affine, flat nor noetherian. An explicit semilinear equivalence relates native restricted-top sections to ORIGINAL sections over W using the actual open-restriction coefficient isomorphism; the original module action is not replaced silently.

Focused Lean: 15.5 seconds, unchanged 180-second / 200,000-heartbeat / 6.5-GB bounds. Printed axioms propext, Classical.choice, Quot.sound. No failed drafts or compiled artifacts included.

This identifies the SOURCE of the eventual canonical pushforward base-change map, not its target or invertibility. Open: actual local canonical pushforward base-change invertibility, source-open/iterated-family instantiation of checked pasting, global isomorphism, arbitrary nonnoetherian source descent/general source extension and actual family Weierstrass.
