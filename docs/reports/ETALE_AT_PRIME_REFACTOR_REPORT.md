# `EtaleAtPrime` refactor report

## Old and new predicates

The former `EtaleAtPrime A B q` was `Algebra.Etale A_p B_q`. It is preserved as
`StrongEtaleLocalRingMap A B q`. The corrected `EtaleAtPrime` is
`Algebra.IsEtaleAt A q`, i.e. formal étaleness of `A → B_q`. The old predicate was
too strong because its finite-presentation component need not survive arbitrary prime
localization.

## Changed declarations and retained implications

- `EtaleAtPrime`, `nonEtaleLocus`, and `notMem_nonEtaleLocus_iff` now use the correct
  predicate.
- `mem_etaleLocus_iff_etaleAtPrime` identifies it definitionally with Mathlib's locus.
- `etaleAtPrime_of_strongLocalRingEtale` proves the one valid general implication.
- `etaleAtPrime_of_equiv` retains the explicit strong finite Kummer/equivalence route
  and then applies that implication.
- `etaleAtPrime_of_localKummerPresentation` therefore still proves the corrected fact.
- `etaleAtPrime_primeTransform`, `etaleAtPrime_of_same_galois_orbit`, and
  `all_branches_etale_of_one` transport the corrected formal-étaleness predicate.
- `etale_of_forall_etaleAtPrime` now reaches `Algebra.etaleLocus_eq_univ_iff` directly,
  with global finite presentation supplying the separate finiteness requirement.

The local Kummer equivalence theorem genuinely establishes the old strong condition as
an intermediate fact; no converse is claimed generally.

## Purity and finite-level GST

`VerticalHeightOne`, `FiniteCoverElimination`, `GaloisElimination`,
`ComponentwiseKummerInput`, and `GSTFiniteLevel` all elaborate against the redefined
predicate. Their branch locus is now the actual non-étale locus rather than the locus
where a local-ring map fails finite presentation.

## Verification

Full `lake build` succeeds (8095 jobs). The printed axioms for the strong-to-pointwise
bridge, conjugate-prime transport, and local-to-global theorem are exactly `propext`,
`Classical.choice`, and `Quot.sound`. The source scan finds no executable `sorry` or
`admit`, custom axioms, `unsafe`, or `implemented_by`; it reports only the pre-existing
resolved `all_goals try exact?` in `Conditional/HenselianFactorTransitivity.lean`.
