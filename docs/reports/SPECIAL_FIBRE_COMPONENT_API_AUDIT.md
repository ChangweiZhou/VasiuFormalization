# Special-fibre component API audit

The pinned affine-spectrum API already contains the needed direct correspondences.

## Relevant declarations

- `Ideal.primeSpectrumQuotientOrderIsoZeroLocus` gives the order isomorphism
  between `Spec (A ⧸ I)` and the zero locus of `I` in `Spec A`.
- `Ideal.minimalPrimes_eq_comap_quotient_mk` identifies primes minimal over `I`
  with contractions of minimal primes of `A ⧸ I`.
- `Ideal.minimalPrimes.equivIrreducibleComponents` gives an order equivalence
  from minimal primes over an ideal to irreducible components of its zero locus.
- `minimalPrimes.equivIrreducibleComponents` specializes this to minimal primes
  of a ring and irreducible components of its whole prime spectrum.
- `PrimeSpectrum.zeroLocus_minimalPrimes` states that zero loci of minimal
  primes are precisely the irreducible components.
- `PrimeSpectrum.zeroLocus_ideal_mem_irreducibleComponents` characterizes when
  a zero locus is an irreducible component.
- `PrimeSpectrum.closure_singleton` identifies the closure of a point with the
  zero locus of its prime ideal.
- `Ideal.Quotient.mk_surjective` supplies surjectivity of the quotient map.

## Intended direct construction

For `I = Ideal.span {algebraMap V A π}` and `p ∈ I.minimalPrimes`, use
`Ideal.minimalPrimes_eq_comap_quotient_mk` to choose the unique minimal prime
`pbar` of `A ⧸ I` whose contraction is `p`.  Define the component as
`PrimeSpectrum.zeroLocus pbar`.  Membership is then definitionally the
containment `pbar ≤ x.asIdeal`, and quotient ideal correspondence converts this
to

```lean
p ≤ x.asIdeal.comap (Ideal.Quotient.mk I).
```

The irreducible-component proof follows from
`PrimeSpectrum.zeroLocus_minimalPrimes` (or directly from
`minimalPrimes.equivIrreducibleComponents`).  Thus the existing three-field
`SpecialFibreComponentPackage` can in principle be removed; no missing topology
theorem was found in the pinned API.
