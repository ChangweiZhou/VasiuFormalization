# Round report: "smooth over a discrete valuation ring ⇒ regular local rings"

Checkpoint: 2026-09-14 (later round).  The previous frontier (revision 5.25)
named, as the single remaining hypothesis of Va3 6.2.3's field `N` for the smooth
test class
(`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_regularStalks`),
the implication

> smooth over a discrete valuation ring ⇒ regular local rings,

adding that it "needs regularity of smooth algebras over a regular base".

That implication is now **proved**, both for rings and for schemes, modulo one
explicitly named input: the regularity of the stalks of a smooth algebra over a
*field* (`SmoothFieldFiberRegularStalksInput`, the proposition carried by the
ported closure in `RequestProject/External/FLT/SmoothRegular/`, which pinned
Mathlib does not provide and which the ported development also leaves as an
input).  Consequently Va3 6.2.3's field `N` for the smooth test class is now a
theorem whose only hypothesis is that field-level input; the normality/regularity
and the flatness/density inputs of the previous rounds are both discharged.

## Build repairs (the checked-out tree did not build)

* `RequestProject/Foundations/RegularLocalCut.lean` had two elaboration errors
  (a kernel-ideal rewrite that had to go through `RingHom.ker_eq_comap_bot`, and
  an application of a `nonZeroDivisors` membership).  Repaired; the file's three
  endpoints (`embDim_le_quotient_succ`,
  `isRegularLocalRing_of_quotient_nonZeroDivisor`,
  `isDomain_of_quotient_nonZeroDivisor_regular`) now compile and use only
  `propext`, `Classical.choice`, `Quot.sound`.
* `RequestProject/External/FLT/SmoothRegular/EtaleLocalization.lean` exceeded its
  heartbeat budget (286 s, then a deterministic timeout) inside a `defeq` search.
  Supplying the two explicit arguments of the `spanFinrank` bound (and using the
  repository's universe-polymorphic `Ideal.spanFinrank_map_le_of_fg'`) removes
  the search: the file now elaborates in about 13 s.

With these two repairs the whole library builds (8940 jobs, no `sorry`, no
`admit`, no custom axioms).

## New modules

### `RequestProject/Foundations/LocalizationQuotientAtPrime.lean`

* `isPrime_map_quotientMk` — for `I ≤ p`, the image of `p` in `A ⧸ I` is prime.
* `isLocalization_quotient_map` — if `S = M⁻¹A` then `S ⧸ I·S` is the
  localization of `A ⧸ I` at the image of `M`.
* `quotientAtPrimeEquiv` — hence `A_p ⧸ I·A_p ≃+* (A ⧸ I)_{p/I}`: cutting a local
  ring by an ideal gives the local ring of the cut scheme.

### `RequestProject/Foundations/SmoothGenericFibreRegular.lean`

* `isLocalization_away_uniformizer` — `Frac O = O[1/ϖ]` for a discrete valuation
  ring `O` with uniformizer `ϖ`.
* `isRegularLocalRing_localization_atPrime_of_smooth_notMem` — **the
  generic-fibre case**: if `A` is smooth over `O` and `ϖ ∉ p`, then `A_p` is
  regular.  Proof: `A[1/ϖ]` is smooth over `Frac O` (smooth over `O` by
  localization, then `Algebra.FormallySmooth.localization_map` for the base, and
  finite presentation over the field from finite type), and `A_p` is its
  localization at `p·A[1/ϖ]`.

### `RequestProject/Foundations/SmoothOverDVRRegularStalks.lean`

* `smooth_specialFibre` — `A ⧸ IA` is smooth over `O ⧸ I` (base change of
  smoothness, transported along `A ⧸ IA ≃ (O ⧸ I) ⊗_O A`).
* `isRegularLocalRing_localization_atPrime_of_smooth_mem` — **the special-fibre
  case**: `A_p` is noetherian, flat and local over the regular local ring `O`,
  its fibre `A_p ⧸ m_O A_p` is the local ring of the smooth residue-field algebra
  `A ⧸ m_O A` at the image of `p` (by `quotientAtPrimeEquiv`), hence regular; the
  flat local ascent
  `RegularFlatLocalAscent.isRegularLocalRing_of_flat_of_isRegularLocalRing_quotient`
  concludes.
* `isRegularLocalRing_localization_atPrime_of_smooth_dvr` — the two cases
  together: **every local ring of a smooth algebra over a discrete valuation ring
  is regular**.
* `isRegularRing_of_smooth_dvr` — the global form.

### `RequestProject/Conditional/Va3SmoothStalksRegular.lean`

* `isRegularLocalRing_stalk_of_smooth` — the scheme-level transport: for a smooth
  `f : Y ⟶ Spec O`, each `Γ(Y, V)` on an affine open is a smooth `O`-algebra
  (affine-local transfer of the `Smooth` morphism property) and the stalk is its
  localization at the prime of the point, so **all local rings of `Y` are
  regular**.
* `isDomain_stalk_of_smooth` — hence they are domains ([Va3, 3.2.1 2)]).
* `normalFlatGenericClopenExtension_smoothTestClass_of_smoothFieldInput` —
  **Va3 6.2.3's field `N` for the smooth test class, with the smooth-over-a-field
  regularity input as its only hypothesis.**

## Accounting

Va3 6.2.3 fields at the corrected modular production index: `E`, `A`, `C`, `I`,
`SFF`, `hrestrict`, `hp2`, `K` (one source equation), `Q` (given `K`), and `N`
for the smooth test class modulo the field-level smoothness input.  Unchanged:
`H`, `R`, `P`, `T`, `G`, `V`, `F`, and the construction of an actual
`ModularPrimeToPICM`.

## Next item

The only remaining input of field `N` is now purely commutative-algebraic and is
recorded in `MATHLIB_GAPS.md`: *a smooth algebra over a field has regular
localizations at all primes*.  The ported closure reduces it to the
standard-smooth case (`kmf2_fiber_input_iff_standardSmooth_case`) and settles the
étale, artinian-reduced and polynomial cases; what is missing is the Jacobian
criterion proper, i.e. that a quotient of a regular local ring by the ideal
generated by the `c` defining equations of a standard smooth presentation with
invertible jacobian is again regular (of dimension `n − c`).  The polynomial ring
over a field is already known to be regular here
(`kmf2_polyasc_isRegularRing_mvPolynomial_fin`), so the missing step is exactly
the independence of the `c` equations in the cotangent space of the local ring at
the point.
