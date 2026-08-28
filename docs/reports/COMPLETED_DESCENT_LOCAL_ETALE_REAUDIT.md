# Completed descent local étale re-audit

`Algebra.Etale A_p B_q` includes finite presentation of `B_q` over `A_p`.
The branch-locus predicate is instead `Algebra.IsEtaleAt A q`, the
scheme-theoretic pointwise notion.  For a finite global cover, localization at
a single target prime need not itself be finitely presented over the source
local ring.  Thus the old local-ring conclusion is stronger than the source
argument needs and its hypotheses may be uninstantiable for the actual branch;
this does not assert that it is false under every adapter.

The old `StrongEtaleLocalRingMap`, full étale descent package, and strong local
cover theorem are retained only as historical compatibility declarations.  The
preferred path now descends `Algebra.FormallyEtale`, then composes with formal
étaleness of localization to obtain `Algebra.IsEtaleAt`.

Match classification:

* `Verified/AffineEtaleLocus.lean`: historical compatibility; safe only with
the extra local finite-presentation input.
* `Verified/EtaleFaithfullyFlatDescent.lean`: historical compatibility for the
old full-étale package; replaced in the preferred path by the narrow formal
étale package.
* `Conditional/CompletedBranchComparison.lean`: the old name occurs only in
`Historical`; the preferred theorem is formal-étale.
* `Conditional/WittLiftToCover.lean` and
`Conditional/GSTFiniteLevelFromWittDensity.lean`: preferred current path,
repaired to contain no dependency on the strong local predicate.
