import RequestProject.Conditional.AE3TorusLieCongruence

/-!
# Public corrected AE.3 nilpotent torus-alignment cone

This entry point exports the corrected AE.3 second-step induction using the
actual predicate `TorusLieCongruentMod N j LieT₁ LieT₂`, a genuine
near-identity unit conjugator, the derived first-order conjugation formula, and
the projector image/kernel intersection argument.  Smooth realization is
indexed by the actual projected Lie element and concludes only the existence
of an actual near-identity group point.

The finite induction is now relative only to two precisely indexed standard
inputs from the source: smooth realization of an actual Lie element over a
square-zero extension, and the actual maximal-torus conjugacy/lifting theorem
which turns that point into next-layer torus-Lie congruence.  No arbitrary
`currentAgreement`, `nextAgreement`, `kernel_centrality`, or
`improve_of_correction` occurs in this public endpoint.

Amalgamated sums and global schematic-closure identification remain open.
-/
