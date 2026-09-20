# Round report: the Jacobian criterion — Va3 6.2.3's field `N` becomes unconditional

Checkpoint: 2026-09-15.  The previous frontier (revision 5.26) named exactly one
remaining input of Va3 6.2.3's field `N` for the smooth test class
(`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_smoothFieldInput`):

> `SmoothFieldFiberRegularStalksInput`: a smooth algebra over a field has regular
> localizations at all its primes,

and identified the missing step as *the Jacobian criterion proper* — the
independence, in the cotangent space of the local ring at the point, of the `c`
defining equations of a standard smooth presentation with invertible jacobian.

That input is now **proved**, and with it every statement of the previous rounds
that carried it as a hypothesis becomes unconditional.  The whole library builds
(`lake build`, 8944 jobs before this round, 8948 after), with no `sorry`, no
`admit`, and no custom axioms; the new endpoints are checked in file with
`#print axioms` and use only `propext`, `Classical.choice`, `Quot.sound`.

## The mathematical point

The classical difficulty is that the point need not be rational: at a prime `P`
of `k[x_ι]` with residue field larger than `k`, the cotangent space `m/m²` is not
spanned by the `dxᵢ`, so the naive "evaluate the jacobian at the point" argument
does not apply.  The proof used here avoids residue fields entirely and works at
an arbitrary prime, by *differentiating a putative relation*:

if `f i₀` were dependent, then after clearing denominators there are `s ∉ P`,
`a ∈ P²` and coefficients `c j` (with `c i₀ = 0`) such that

    s · f i₀ = a + ∑ j, c j · f j .

Applying the derivations `∂/∂x_{mp l}` and reducing modulo `P` kills every term
containing a factor `f j ∈ P`, and kills `∂a` because a derivation maps `P²` into
`P`.  What survives is

    s · ∂_{l} f i₀ ≡ ∑ j, c j · ∂_{l} f j    (mod P)   for every l,

i.e. a vector `v` with `v i₀ = s̄ ≠ 0` in the kernel of the jacobian matrix over
the domain `k[x_ι] ⧸ P`.  Multiplying by the adjugate gives `det · v = 0`, and
`det ∉ P` by the invertibility of the jacobian — a contradiction.

## New modules

### `RequestProject/Foundations/JacobianIndependence.lean`

* `VasiuICM.Foundations.Derivation.mem_of_mem_sq` — a derivation maps `I ^ 2`
  into `I` (Leibniz rule plus additivity).
* `VasiuICM.Foundations.jacobian_no_relation` — the derivation argument above:
  with relations inside a prime `P` and jacobian determinant outside `P`, no
  relation `s · f i₀ = a + ∑ j, c j · f j` with `a ∈ P ^ 2`, `c i₀ = 0`,
  `s ∉ P` exists.

### `RequestProject/Foundations/RegularQuotientIndependent.lean`

* `VasiuICM.Foundations.isRegularLocalRing_quotient_span_prefix_of_independent` —
  the quotient of a regular local ring by finitely many *sequentially
  independent* elements (`f i ∉ m ^ 2 + (f 0, …, f (i-1))`, which is the form the
  jacobian computation delivers) is again a regular local ring.  The induction
  iterates the ported one-element statement
  `RegularQuotientEngine.isRegularLocalRing_quotient_span_singleton` and
  identifies the iterated quotient through `DoubleQuot.quotQuotEquivQuotSup`.

### `RequestProject/Foundations/StandardSmoothRegular.lean`

* `VasiuICM.Foundations.exists_coeff_of_mem_span_image` — extraction of explicit
  coefficients vanishing at an index outside the generating subfamily.
* `VasiuICM.Foundations.isRegularRing_mvPolynomial_of_finite` — a polynomial ring
  in finitely many variables over a field is regular (the ported `Fin n` case,
  transported along a renaming isomorphism).
* `VasiuICM.Foundations.isRegularRing_of_isStandardSmooth` — **a standard smooth
  algebra over a field is a regular ring**: for a prime `q` of
  `B = k[x_ι] ⧸ (f_σ)` with preimage `p`, the local ring `B_q` is the quotient of
  the regular local ring `k[x_ι]_p` (localization at `p` of a regular ring) by the
  `σ` relations, which are independent by `jacobian_no_relation`; the
  identification of `B_q` with that quotient is the previous round's
  `quotientAtPrimeEquiv`.
* `VasiuICM.Foundations.smoothFieldFiberRegularStalksInput` — **the input
  itself**, through the ported reduction of the general smooth case to the
  standard smooth case (`kmf2_fiber_input_of_standardSmooth_case`).

### `RequestProject/Verified/SmoothRegularStalksUnconditional.lean`

The unconditional forms of the previous round:

* `isRegularLocalRing_localization_atPrime_of_smooth_dvr'`,
  `isRegularRing_of_smooth_dvr'` — smooth over a discrete valuation ring ⇒
  regular, with no hypothesis;
* `isRegularLocalRing_stalk_of_smooth'`, `isDomain_stalk_of_smooth'` — the local
  rings of a smooth scheme over the arithmetic base of [Va3, 3.2.3] are regular,
  hence domains ([Va3, 3.2.1 2)]);
* `normalFlatGenericClopenExtension_smoothTestClass_unconditional` — **Va3 6.2.3's
  field `N` for the smooth test class, with no remaining hypothesis.**

### `RequestProject/Foundations/SmoothOverRegularBase.lean`

The field case also removes the dimension restriction of the previous round:

* `isRegularLocalRing_atPrime_of_smooth_over_domain_of_comap_eq_bot` — over a domain, a prime
  of a smooth algebra contracting to `⊥` has a regular local ring (the generic fibre, obtained
  from the base change to the fraction field, which is the localization of the algebra at the
  image of the nonzero elements of the base).
* `isRegularLocalRing_atPrime_of_smooth_over_regular`,
  `isRegularRing_of_smooth_over_regular` — **smooth over an arbitrary regular ring ⇒ regular**:
  localizing the base at the contracted prime replaces the one-dimensional case split, the
  fibre is the local ring of the smooth `O ⧸ p`-algebra `A ⧸ pA` at a prime contracting to
  `⊥`, and the flat local ascent concludes.

## Accounting

Va3 6.2.3 fields at the corrected modular production index: `E`, `A`, `C`, `I`,
`SFF`, `hrestrict`, `hp2`, `K` (one source equation), `Q` (given `K`), and now
`N` for the smooth test class **unconditionally**.  Unchanged: `H`, `R`, `P`,
`T`, `G`, `V`, `F`, and the construction of an actual `ModularPrimeToPICM`.

## Next item

With `N` closed, the remaining fields are the Shimura-theoretic ones.  `H` is
still blocked on the canonical Shimura Hecke action; the `𝓜`-coordinate equation
left inside `K` remains a source input; `T` (descent of the extension property
along Vasiu pro-étale covers) needs effective descent of morphisms along
pro-finite covers together with stability of the healthy regular test class under
such covers, which in turn needs the purity of the branch locus that the project
records as `Open`.
