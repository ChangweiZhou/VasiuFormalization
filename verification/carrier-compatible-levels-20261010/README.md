# Actual carrier and compatible-level comparison checkpoint

Seven new proof modules construct the original representing-algebra and scheme
isomorphisms from the proved natural Drinfeld-point equivalence, prove their
forgetting square, and restrict them to the literal prescribed-marking fibres.
The original lower marking is retained across nested-level transitions.

The comparison is over an arbitrary commutative coefficient ring. The compatible
level consumers use the existing étale-torsion hypotheses; the lowering endpoint
supplies those instances at invertible levels. No reducedness hypothesis or
supplied algebra/scheme comparison is added.

`check-results.json` records the exact checked source and log hashes for these
seven modules and `Verification/CarrierCompatibleLevels.lean`. The focused
endpoint check prints the full signatures and axiom dependencies of the scheme
isomorphism, compatible-point equivalence, prescribed-fibre isomorphism, and
transition theorem. Every endpoint depends only on `propext`, `Classical.choice`,
and `Quot.sound`; no `sorryAx` occurs. All checks used Lean 4.28, one thread,
6500 MB, and a 180-second per-file bound. Existing prerequisite artifacts were
reused. The unaccepted diagnostic artifacts are excluded from this checkpoint.

The independent canonical generic Shimura tower/action and reciprocity,
arbitrary elliptic-family presentations/descent, and healthy-regular extension
property for the full inverse limit remain open. Finite quotients retain smooth
finite-type geometry and the specified extensible-pair extension property.
Full EP remains a property of the inverse limit. This is not M1 or Target M
completion.
