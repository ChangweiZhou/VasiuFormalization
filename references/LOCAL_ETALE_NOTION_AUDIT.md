# Audit of the former `EtaleAtPrime` notion

The old definition in `Verified/AffineEtaleLocus.lean` required
`Algebra.Etale A_p B_q`. This was stronger than scheme-theoretic étaleness at `q`
because it imposed finite presentation on the local-ring map. It has now been preserved
under the honest name `StrongEtaleLocalRingMap`. `EtaleAtPrime` is now
`Algebra.IsEtaleAt A q`, and `nonEtaleLocus` is therefore the actual complement of
Mathlib's étale locus.

## Downstream classification

- `Verified/LocalKummerPresentation.lean`: **safe because a separate finite-presentation
  theorem is proved**. The explicit Kummer algebra is `Algebra.Etale` over `A_p` and an
  algebra equivalence identifies it with `B_q`; the strong fact is used only to imply
  the corrected pointwise fact.
- `Verified/GaloisPropagation.lean`: formerly **unnecessarily strong but repairable**.
  It now transports `FormallyEtale A (Localization.AtPrime q)` directly across the
  conjugate-prime localization equivalence. Orbit propagation and
  `all_branches_etale_of_one` consequently use the corrected predicate.
- `Verified/VerticalHeightOne.lean`: **unnecessarily strong but repairable**; its
  interfaces are predicate-parametric and now refer to the corrected definition.
- `Verified/FiniteCoverElimination.lean`: formerly **logically dangerous for the
  branch-locus/purity argument**, because its quantified bad locus inherited the strong
  predicate. It now quantifies the actual pointwise non-étale locus.
- `Verified/GaloisElimination.lean`: formerly **logically dangerous** for the same
  reason; it now consumes the corrected branch predicate.
- `Conditional/ComponentwiseKummerInput.lean`: **safe through the separately proved
  local Kummer presentation**, and now propagates the corrected predicate.
- `Conditional/GSTFiniteLevel.lean`: formerly **logically dangerous** at the finite
  branch-locus interface; the imported elimination chain now uses the corrected locus.

No converse from `EtaleAtPrime` to `StrongEtaleLocalRingMap` is asserted.
