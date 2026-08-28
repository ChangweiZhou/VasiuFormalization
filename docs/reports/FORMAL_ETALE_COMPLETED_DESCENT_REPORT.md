# Formal-étale completed descent report

The completed selected factor remains finite étale.  Its `formallyEtale` field
is transported through `CompletedSelectedBranchComparison`, and the resulting
formal étaleness of the tensor product is descended through the completed base
map.  No finite-presentation assumption is imposed on the original local
branch.  The Witt theorem now proves formal étaleness of the local-ring map and
uses the direct formal-étale-to-`Algebra.IsEtaleAt` bridge.

The full project builds.  The preferred Witt and finite-level files contain no
uses of `StrongEtaleLocalRingMap`,
`strongLocalRingEtale_of_wittLiftToCover`, or the historical strong local-cover
theorem.
