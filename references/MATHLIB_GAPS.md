# Missing Mathlib infrastructure — Hodge completed-local update

## Available in pinned Mathlib

- `ringKrullDim_succ_le_of_surjective`: a surjection whose kernel contains a
  non-zero-divisor lowers Krull dimension by at least one.  Since every nonzero
  element of a domain is a non-zero-divisor, this proves the required
  equal-dimension injectivity theorem directly, without a separate
  nonzero-prime-quotient dimension-drop package and without Noetherianity.
- `AlgEquiv.ofBijective` gives the completed-local algebra equivalence after
  injectivity and surjectivity are proved.
- `Algebra.FormallySmooth.of_equiv` transports ordinary discrete algebraic
  formal smoothness across an equivalence. It is not the completed-local
  criterion used by the source.
- Quotient-by-kernel equivalences are available as
  `RingHom.quotientKerEquivOfSurjective` and
  `Ideal.quotientKerAlgEquivOfSurjective`.

## Narrow standard input still absent

Pinned Mathlib has `IsAdicComplete`, `IsLocalHom`, local-ring maximal ideals,
residue-field maps, and Nakayama infrastructure, but no packaged theorem saying
that a local map of complete Noetherian local rings which is surjective both on
residue fields and on maximal ideals modulo squares is surjective. The source
invokes Cohen's structure theorem/Nakayama for exactly this step. It is isolated
in `Conditional/CompleteLocalTangentSurjectivity.lean` as
`CompleteLocalTangentSurjectivityPackage`, whose only conclusion is
surjectivity. Both hypotheses are essential: cotangent surjectivity alone is
vacuous for a proper field extension. The package mentions no Vasiu-specific
geometry, injectivity, dimension comparison, algebra equivalence, or formal
smoothness.

Pinned Mathlib also has no predicate identifying an arbitrary algebra with the
completion of a local ring, and no theorem detecting formal smoothness of an
original essentially finite-type local algebra from a power-series completion.
The narrow missing criterion is isolated in
`Conditional/CompletedLocalSmoothnessCriterion.lean`; its conclusion concerns
the original local algebra, never ordinary formal smoothness of a completed
power-series ring.

---

# Missing Mathlib infrastructure — iteration 16 update

## Built here this iteration (not in Mathlib in this shape)
- `existsUnique_proj_of_map_to_local`: a unital ring hom from a finite product of
  commutative rings to a local ring factors through exactly one projection.
  (Idempotent-in-local-ring triviality + orthogonal idempotent bookkeeping.)
- Structure-level factor projections/idempotents and
  `existsUnique_factor_of_map_to_local` for
  `HenselianFiniteAlgebraDecomposition`.

## Used from Mathlib
- `Module.Finite.baseChange` (instance) ⇒ `completedBaseChange_moduleFinite`.
- `Algebra.TensorProduct.productMap` ⇒ `completedBaseChangeSection`.
- `IsLocalRing.isUnit_or_isUnit_one_sub_self`, `RingHom.FaithfullyFlat`,
  `UniqueFactorizationMonoid`, `IsSepClosed`, `HenselianLocalRing`.

## Interface corrections
- `HenselianFiniteAlgebraDecomposition` now requires `[HenselianLocalRing R]`
  and exposes `Fintype`/`DecidableEq` on the index set (was a bare `Finite`).
- `GSTCompletedLocalBaseData` (new) records the completed strictly henselian
  local base; the factor decomposition is to be applied to the *completed* base
  change, not to `R_i = (A_i)_{𝔮_i}` (which need not be henselian).

## Still missing / open (require the geometric completion input)
- A constructed instance of `GSTCompletedLocalBaseData` for the actual stage
  tower (the completion `R_i → W(k)[[x]]` at a geometric point).
- Invariants-commute-with-flat-base-change for the order-two Reynolds operator
  in the completed setting (`completedAdjacent_isInvariant`, new-prompt §9).

---

# Missing Mathlib infrastructure — iteration 15 update

## Architectural correction (review)
The upper-prime localization `Localization.AtPrime q_{i+1}` is **not** in general
module-finite over `R_i = Localization.AtPrime q_i`; only the *base-changed*
algebra `C_{i+1} = R_i (x)_{A_i} A_{i+1} = (q_i.primeCompl)^{-1} A_{i+1}` is finite
over `R_i`.  The stale assumption that the upper localization is the finite
selected factor is removed.  (Mathlib note: `Localization.finite_of_primesOver_eq_singleton`
does give finiteness of `Localization.AtPrime q_{i+1}` over `R_i` **when there is a
unique prime over `q_i`** — exactly the `D_i = Q_i` case; the split `D_i = 1` case
is genuinely not finite, confirming the correction.)

## Gaps closed / used this iteration (no new external axioms)
- Localized fixed ring `(M^-1 B)^Q = M^-1 A`: **built here** as
  `isInvariant_localization` (orbit-norm/denominator argument, `B` a domain,
  `M` mapping to non-zero-divisors).  Not present in Mathlib.
- Module-finiteness of the base change: `Module.Finite.of_isLocalization`
  (present in Mathlib) ⇒ `adjacentBaseChange_moduleFinite`.
- Diagonal invariants of the swap: **built here** (`SwapInvariants.lean`).

## Standard external packages isolated (Conditional/StandardHenselianLocalAlgebra.lean)
- `HenselianFiniteAlgebraDecomposition`: finite algebra over a henselian local
  ring is a finite product of local factors (Stacks 04GG).  Mathlib has
  `HenselianLocalRing` but not this structure theorem.
- `StrictHenselianEtaleLocalTrivialityPackage`: finite étale local algebra over a
  strictly henselian ring is `~=` the base (Stacks 04GK).  Not in Mathlib.
- `HeightOneLocalizationDVRPackage`: height-one localization of the regular/UFD
  source is a DVR (Stacks 0BCH).  Present in Mathlib in pieces
  (`IsLocalization.AtPrime` + regular/1-dim), packaged here for direct use.

These remain the narrowest external inputs; all downstream Vasiu-specific
deductions (split/full dichotomy, order-two generic fibre, horizontal parity,
sectioned quadratic contradiction, local 2-group conclusion) are to be proved.

# Missing Mathlib infrastructure — iteration 14 update

## Progress this iteration (no new Mathlib gaps)
The fixed-field / localization bridge (new-prompt §2–§10) was built entirely on
existing Mathlib API — no new external gaps were needed:
- `IsFractionRing.fieldEquivOfAlgEquivHom`, `FractionRing.liftAlgebra` (action
  lift to fraction fields);
- `Algebra.IsInvariant`, `Algebra.IsInvariant.isInvariant` (fixed-ring API);
- `isIntegrallyClosed_iff`, `IsIntegrallyClosed.isIntegral_iff`,
  `IsIntegral.map`, `IsIntegral.tower_top` (normality);
- `Localization.localRingHom`, `IsLocalization.lift` (selected local tower);
- `Ideal.pointwiseMulSemiringAction`, `MulAction.stabilizer`,
  `Subgroup.card_subgroup_dvd_card` (decomposition subgroup).
The generic `isInvariant_fractionRing` (fixed-field theorem `Frac(B)^Q = Frac(A)`)
was proved directly by the orbit-norm/denominator argument.

## Standing blocker for the strong local (2)-group target (new-prompt §10, §12–§13)
The next required, genuinely external, input is:

**Decomposition of a localized finite (Galois-type) algebra into a product of
local factors indexed by the primes above the base prime.**

- Exact use: given the finite `Q_i`-invariant extension `A_i ⊆ A_{i+1}` with
  `A_i = A_{i+1}^{Q_i}` and the selected primes `𝔮_i = 𝔮_{i+1} ∩ A_i`, describe
  the localization `(A_{i+1})_{𝔮_i}` (equivalently `R_i ⊗ A_{i+1}`) as a finite
  product of local rings permuted transitively by `Q_i`, the factor at `𝔮_{i+1}`
  being `R_{i+1}` with residual/decomposition group `D_i = Stab_{Q_i}(𝔮_{i+1})`.
- Consequence needed: `D_i = 1` ⟹ the localized branch `R_i → R_{i+1}` is an
  isomorphism onto a split/étale factor; `D_i = Q_i` ⟹ the selected local
  extension carries the order-two generic action (so the earlier quadratic
  machinery applies to the actual selected branch).
- Smallest missing theorem shape:
  `[Algebra.IsInvariant A B G] [Finite G] (P : Ideal A) [P.IsPrime]` with the
  primes of `B` over `P` forming one `G`-orbit ⟹
  `Localization.AtPrime P ⊗[A] B ≃ₐ[Localization.AtPrime P]
     ∏ Q ∈ primesOver P, Localization.AtPrime Q`, with the factor projection
  `Q`-equivariant and `Stab_G(Q)`-linear.
  (Mathlib has `Algebra.IsInvariant.exists_smul_of_under_eq` — transitivity of the
  `G`-action on primes over `P` — but not the localized product decomposition.)

Direct/restricted routes attempted: the transitivity input exists
(`Algebra.IsInvariant.exists_smul_of_under_eq`, `orbit_eq_primesOver`), but the
product-decomposition of the localization is not available and is not derivable
without substantial new development; it is therefore isolated here as the exact
external input, rather than assumed.  Tasks §11–§13 (`horizontalEven_of_...`,
first-bad-stage selection, `sectioned_finite_twoGroup_localCover_isEtale`) and
§14–§15 (Witt lifts, finite-level GST) sit downstream of this decomposition.

# Missing Mathlib infrastructure — iteration 12 update

## Status corrections (this iteration)
- The sectioned quadratic étale conclusion
  `VasiuICM.Verified.sectioned_quadratic_normalization_isEtale` is **PROVED**
  (see `Verified/SectionedQuadraticEtale.lean`); any earlier text below marking
  it "Open" is obsolete and superseded by the iteration-11/12 notes.
- New Phase III core: `exists_sqrtGenerator_of_orderTwo_aut` and the bridge
  `QuadraticGenericFiberData.ofOrderTwoAut` (in `Verified/QuadraticFromOrderTwo.lean`)
  produce the quadratic generic-fibre data from an order-two field automorphism
  with fixed field `K` — **no new Mathlib gap**; proved directly from
  `Algebra.adjoin`/`Subalgebra` API.
- New Phase I algebra layer: `Verified/TwoGroupTowerAlgebra.lean`
  (`StageRing`, `adjacentHom`, `stageIncl`, `lastEquiv`, `zeroEquiv`,
  `stageSection`) — **no new Mathlib gap**; built from `Subring`/`RingEquiv` API.

## Still-open gaps toward the local (2)-group étale theorem
- **Quotient action** `Q_i = H_i/H_{i+1}` on `A_{i+1} = B^{H_{i+1}}` as a
  `MulSemiringAction` (protocol §8), and the adjacent invariant-ring identity
  `Algebra.IsInvariant A_i A_{i+1} Q_i` (protocol §9): not yet formalized.
  Requires descending the restricted `H_i`-action through the normal subgroup
  `H_{i+1}` — group-action descent infrastructure.
- **Localization of the quotient action** at the selected prime (protocol §12).
- **Regular-local/UFD preservation** under finite étale extensions of
  `W(k)[[x_1,…,x_d]]` (protocol §19): still an external package.

# Missing Mathlib infrastructure — iteration 10 update

## Gaps closed using existing Mathlib (no new axioms)
- **Induced fraction-field algebra** `Frac(R) → Frac(E)`: available via
  `FractionRing.liftAlgebra` + `FractionRing.isScalarTower_liftAlgebra` (given
  `[Algebra R E] [FaithfulSMul R E]`).
- **Integral element of a fraction ring lies in an integrally closed base**:
  `IsIntegrallyClosed.isIntegral_iff` + `Polynomial.monic_X_pow_sub_C`
  (used in `adjustedRoot_mem_normalization`).
- **Denominator clearing**: `IsFractionRing.div_surjective` /
  `IsLocalization.mk'_surjective` (used in `fractionRing_squareRepresentative`).

## Still missing (keeps the étale conclusion Open)
- **Uniqueness of the integral closure** identifying `E ≃ R[T]/(T²-u)`, and
  **finite-étale-over-normal ⇒ normal** for the tame quadratic algebra, are not
  assembled; hence `sectioned_quadratic_normalization_isEtale` stays an Open
  conjecture.

---

# Missing Mathlib infrastructure — iteration 9 update

## Gap CLOSED using existing Mathlib
- **Invariant-ring prime transitivity** was *found* in Mathlib:
  `Algebra.IsInvariant` + `Algebra.IsInvariant.exists_smul_of_under_eq`
  (`Mathlib/RingTheory/Invariant/Basic.lean`). No new development was needed; the
  project's `primes_transitive_of_fixedRing` is a thin wrapper + a convention
  bridge to the file's `primeTransform` action. This removes the former
  `primes_transitive` assumption entirely.

## Remaining gaps (for the sectioned quadratic theorem)
- No packaged "quadratic finite étale field algebra over `R[1/π]` ⟺ `K(√z)`"
  API; the degree-2 generic structure is currently recorded as structured data.
- No ready `R = V[[x₁,…,x_d]]` instance chain giving `UniqueFactorizationMonoid`
  + integrally closed + `2 ∈ Rˣ` together with the "even valuations away from
  `(π)`" extraction from generic étaleness (Stage C).
- Normalization of a finite cover as an actual `R`-algebra `E` with the section
  `E → V` is still modeled by hand.

---

# Missing Mathlib infrastructure

Per Section 17 of the iteration protocol.  For each gap: the desired theorem, the
smallest reusable abstraction, a proposed module, whether a restricted affine
theorem suffices for now, and upstream suitability.

| Gap | Desired theorem | Smallest reusable abstraction | Proposed module | Restricted affine suffices now? | Upstream-suitable? |
|-----|-----------------|-------------------------------|-----------------|--------------------------------|--------------------|
| Zariski–Nagata purity of the branch locus (`[Gr2, Exp. X, Thm. 3.4(i)]`, SGA 2) | `X` regular locally Noetherian, `Y → X` finite generically étale with `Y` normal, unramified in codimension one ⇒ finite étale (branch locus pure of codim one) | over a regular local ring / normal domain; input: reflexive/flat finite cover unramified at height-one primes | `CommutativeAlgebra/Purity.lean` | **partially** — the `dim = 1` (DVR) *étaleness criterion* `Verified.dvr_etale_of_finite_torsionFree_formallyUnramified` exists but is **not** a restriction of Zariski–Nagata; the genuine higher-dim theorem is missing.  Kept as the structured input `Verified.FiniteCoverPurityData` | yes (genuine gap in Mathlib) |
| Branch locus of a morphism | the closed non-étale locus `{y | ¬ étale at y}` of a (finite) morphism, as a genuine closed subscheme/subset | complement of the étale locus; support of `Ω_{Y/X}` for the finite case | `AlgebraicGeometry/BranchLocus.lean` | **abstraction only**: `Verified.FiniteCoverPurityData.branchLocus` models it as a closed `Set` equal to the non-étale locus | yes |
| Étale locus openness | the locus where a morphism is étale is open | `IsOpen {y | étale at y}` for locally-finite-presentation morphisms | `AlgebraicGeometry/EtaleLocus.lean` | assumed as the field `FiniteCoverPurityData.isClosed_branchLocus` | yes |
| Codimension of special fibres | codimension (`Order.coheight` in `IrreducibleCloseds`) of the fibre of a flat morphism to a DVR; components of an effective Cartier divisor are codim one | topological codimension via `Order.coheight`; effective-Cartier-divisor components | `AlgebraicGeometry/FibreCodimension.lean` | **partially**: `Verified.verticalCodimOne_isXkComponent` proves the codim-1-inside-codim-1-component ⇒ equals-component step topologically; the effective-Cartier-divisor input is assumed | yes |
| Irreducible components of Cartier divisors | every irreducible component of an effective Cartier divisor on a scheme flat over a DVR has codimension one | pure-codimension-one of a principal divisor (Krull's principal ideal theorem, geometric form) | `AlgebraicGeometry/CartierDivisorComponents.lean` | assumed (hypothesis of `verticalCodimOne_isXkComponent`) | yes |
| Normalization of schemes | integral closure of `X` in a finite generically étale extension of its function field, as a scheme finite over `X` | `IsIntegralClosure` for the affine pieces (present); the *scheme-level* glueing is missing | `CommutativeAlgebra/Normalization.lean` | partially — affine `IsIntegralClosure` exists | yes |
| Finite étale inverse systems (pro-étale tower) | the projective limit of a filtered inverse system of finite étale covers with finite transition maps is pro-(finite étale); étaleness at each finite level ⇒ pro-étaleness of the limit | inverse limit of finite étale `X`-algebras; base change/limit compatibility | `AlgebraicGeometry/ProEtaleTower.lean` | **no** — finite-level étaleness is `Verified.etaleAt_of_dense_etaleLocus`; the inverse-limit passage is `Open` (see `SOURCE_LEDGER.md` §3) | yes |
| Finite group-scheme quotients / torsors | free action of a finite (étale) group ⇒ quotient exists and the map is finite étale (a torsor) | `B^G ⊆ B` finite étale under a free action; affine descent | `GroupSchemes/CentralQuotient.lean` | partially — affine integrality core `AffineDescent.fixedSubring_isIntegral` proved; freeness/étale-torsor missing | yes |
| Reductive group schemes over a base | smooth affine group scheme with reductive fibres; root data; Chevalley construction | `Mathlib` has linear algebraic groups over a field but not the relative reductive theory | `GroupSchemes/Reductive.lean` | no | long-term |
| `p`-divisible groups & Dieudonné theory | `p`-divisible groups, Dieudonné modules, Newton/Hodge slopes, ordinary decomposition | none in Mathlib | `Crystalline/Dieudonne.lean` | no | long-term |
| Crystals / `F`-crystals with connection & filtration | filtered `F`-crystal, horizontal tensors, splitting cocharacters | none | `Crystalline/FCrystals.lean` | no | long-term |
| Serre–Tate deformation theory | deformation functor of an ordinary `p`-divisible group; Serre–Tate coordinates; canonical lift | none | `Deformation/SerreTate.lean` | no | long-term |
| Divided-power subring of `K_0[[T]]` | Vasiu's specific divided-power ring; normalization; extension of the constant-term map | Mathlib has `DividedPowers` but not this ring or its normalization | `HodgeType/DividedPowerBridge.lean` | no | medium |
| Formal / Shimura towers | projective system of schemes with level and Hecke actions and generic-fibre identifications | none | `Foundations/Towers.lean` | modelled abstractly in `Framework.lean` | project-specific |

## Implemented reusable pieces (this repository)

* `Verified.dvr_etale_of_finite_torsionFree_formallyUnramified` (formerly
  `dvr_restricted_purity`) — the one-dimensional étaleness criterion over a DVR
  (`FinitePresentation + Flat + FormallyUnramified ⇒ Etale`, deriving flatness
  from torsion-free finiteness over the PID and finite presentation from
  Noetherianity).  A clean, reusable affine building block; **not** a proof of
  Zariski–Nagata purity.
* `Verified.dense_meets_irreducibleComponent` — a dense subset of a Noetherian
  space meets every irreducible component (reusable topology).
* `Verified.etaleAt_of_dense_etaleLocus` /
  `Verified.etale_everywhere_of_dense_kummer_lifts` — finite-level
  density–branch-locus elimination, with purity as the structured input
  `FiniteCoverPurityData`.
* `Verified.verticalCodimOne_isXkComponent` — the vertical codimension-one lemma
  via `Order.coheight`.
* `Verified.kummerAlgebra_isEtale_of_exponent_zero` — the tame Kummer algebra is
  finite étale via a `StandardEtalePair` Bézout identity.
* `AffineDescent.fixedSubring_isIntegral` — `B` is integral over `B^G` for a
  finite group action (affine core of finite group-scheme quotients).


---
## Iteration 11 update
- Used `minpoly.isIntegrallyClosed_eq_field_fractions` (minimal polynomial over
  Frac(R) has R-coefficients for R integrally closed) — present in Mathlib; central
  to the integral-closure descent `coords_mem_range`.
- No Mathlib lemma "finite étale over a normal domain ⟹ integrally closed" was
  needed: the descent was done directly via the trace/norm minimal polynomial
  (`minpoly_frac_eq_quad`), avoiding a general normalization library.
- Heavy proofs `minpoly_frac_eq_quad` and `coords_mem_range` require
  `set_option maxHeartbeats 1000000` (elaboration cost, not a soundness issue).
- `AdjoinRoot.liftHom` is deprecated in favour of `AdjoinRoot.liftAlgHom` (different
  signature); the deprecated form is still used and emits one benign warning.

## Iteration 13 notes
- Mathlib has `Algebra.IsInvariant.isIntegral` (finite-group invariants are
  integral) — used directly for `adjacent_isIntegral`. Mathlib also provides
  `MulSemiringAction (G ⧸ H) (FixedPoints.subring B H)` and
  `Algebra.IsInvariant A (FixedPoints.subalgebra A B H) (G ⧸ H)` in
  `RingTheory/Invariant/Basic.lean`.
- **Gap:** no direct "the fixed subring of a finite group acting on an integrally
  closed domain is integrally closed" lemma keyed to `Algebra.IsInvariant` /
  `FixedPoints.subring`. Needed for stage normality (Phase II §12); would require
  a fraction-field-embedding argument. Not yet built.
- **Gap:** no off-the-shelf `Frac(C^Q) = Frac(C)^Q` for a finite group `Q` acting
  on a domain `C` (fraction-field fixed field, Phase II §13). Order-two
  norm-denominator argument is the intended route.

## Completed normalization gap (2026-07-15)

Mathlib supplies flat equalizer lemmas, but the needed tame invariant base-change statement was proved directly here by Reynolds averaging as `isInvariant_baseChange_of_card_isUnit`.

The smallest remaining standard interface needed for the next stage is an **equivariant completed-normalization comparison**: extension of each finite-group automorphism of `R ⊗[R₀] C` to the finite normal completed normalization, compatibility with the normalization map, and the standard generic-fibre comparison. It must not assert the normalized fixed-ring identity or any factor/transitivity/quadratic/étale conclusion; those are downstream deductions. Searches performed included flat tensor equalizers (`Module.Flat.eqLocus_lTensor_eq`) and tensor-product maps; neither supplies normalization functoriality/completion comparison.

## 2026-07 local-étaleness correction

`Verified.EtaleAtPrime` now means Mathlib's scheme-theoretic `Algebra.IsEtaleAt`.
The former stronger `Algebra.Etale A_p B_q` condition is retained only as
`StrongEtaleLocalRingMap`; it is not used to define the branch locus. See
`ETALE_AT_PRIME_REFACTOR_REPORT.md` and `LOCAL_ETALE_NOTION_AUDIT.md`.

## Localized tame fixed rings (2026-07-21)

The project now constructs the localized action. The remaining issue is not just a missing Mathlib convenience theorem: `Algebra.IsInvariant A B G` asserts surjectivity onto invariant elements but does not assert injectivity of `algebraMap A B`. Thus it cannot yield an equivalence `A ≃ₐ _ FixedPoints.subalgebra A B G` without an additional injectivity hypothesis. See `LOCALIZED_TAME_INVARIANT_AUDIT.md`.

## Supersession notice — 2026-07-22

Earlier statements that actual one-step descent, reverse étale-away propagation, or the source-derived completed local theorem were blocked are superseded. `ActualEtaleAwayPropagation.lean` proves propagation through all raw stages and actual selected factors, and `SourceDerivedCompletedLocalTheorem.lean` proves `sectioned_finite_twoGroup_completedCover_isEtale_actual`. The narrow standard product and invariant packages remain explicit inputs; construction of the geometric GST raw tower remains outside this result.


## Preferred Witt-density finite-level route (2026-07-22)

The Kummer component surrogate is superseded as the preferred route. The current chain is: Witt reduction density → a Witt point on every special-fibre component → genuine completed tower data → completed selected cover étale → faithful-flat descent → Galois propagation at the reduction point → integral going-up → generalization in the open étale locus → vertical generic branches étale → purity → finite étale finite-level cover. See `RequestProject/Conditional/GSTFiniteLevelFromWittDensity.lean` and `GST_FINITE_LEVEL_FROM_WITT_DENSITY_REPORT.md`. The remaining explicit geometric input constructs `WittLiftToCoverData`; it does not return an étaleness conclusion.


## Frozen source-derived finite-level GST kernel (2026-07-24)

The preferred finite-level boundary is now `gst_preabelian_finiteLevel_sourceDerived`.
`CanonicalWittLiftGeometry.toWittLiftToCoverData` constructs the canonical adapter
internally from primitive lift geometry, the global `TwoGroupTower`, and
`D.toFiniteGroupQuotientData`; oddness over `A` is derived from `IsUnit (2 : V)`.
The raw completed tower and terminal raw comparison are therefore no longer
caller-supplied.  The old arbitrary-adapter theorem remains only as historical
compatibility.  See `MINIMAL_GST_KERNEL_FINAL_AUDIT.md` for the classified
dependency boundary.
