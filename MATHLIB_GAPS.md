# Closed by the Stacks and Mathlib bridges (2026-12-24, Dec 2 Mathlib upgrade)

The project now builds on Mathlib `b19a33d` (tag `v4.37.0`) with AxiomMath/Stacks at `d759079` and
TauCetiProject/TauCeti at `8da081f` (tag `v4.37.0`) as dependencies. Only the files in
`RequestProject/Bridge/` import them.

* **Effectivity of fpqc descent for affine morphisms over an arbitrary base** (Stacks 0245) and
  **descent of affineness** (Stacks 02L5), listed below as "the single general obstruction to
  the contracted product": now available as
  `VasiuICM.StacksBridge.descentData_isFamilyEffective_of_isAffineHom` and
  `VasiuICM.StacksBridge.isAffineHom_descendsAlong_fpqc`. Building the general contracted
  product `E ×^K V` from them (the quotient recorded by `ContractedProductQuotient`) is not done
  yet; the Stacks statement is phrased with Stacks' `DescentData` for a covering family, and the
  quotient of the round-6H construction has to be packaged as such a datum first.
* **Local finite presentation is fppf local on the source** (Stacks 02VM): proved as
  `VasiuICM.StacksBridge.locallyOfFinitePresentationIsFppfLocalOnSource` from Stacks 036N. The
  algebraic tower-descent input `FinitePresentationFaithfullyFlatTowerDescent` is no longer
  needed; `VasiuICM.StacksBridge.contractedProductQuotient_inputs` gives the auxiliary fppf inputs
  of the contracted product with no general hypothesis left.
* **Smooth over a discrete valuation ring ⇒ domain stalks** (the hypothesis `hStalk` of
  `normalFlatGenericClopenExtension_smoothTestClass`, "regular ⇒ normal ⇒ domain stalks"):
  `VasiuICM.StacksBridge.isDomain_stalk_of_smooth_over_dvr` (Stacks 056S with Mathlib's and
  Stacks' regular local rings). `normalFlatGenericClopenExtension_smoothTestClass_of_dense`
  leaves only the generic-fibre density hypothesis.
* **Geometric connectedness**: Mathlib now has `AlgebraicGeometry.GeometricallyConnected`;
  `VasiuICM.MathlibBridge.hasGeometricallyConnectedFibres_of_geometricallyConnected`
  (`RequestProject/Bridge/GeometricallyConnected.lean`) derives the project's
  `HasGeometricallyConnectedFibres` from it.

Checked and left as they are: the regularity of stalks of a smooth algebra over a field, the
reducedness of smooth schemes over a field and the decomposition of a locally noetherian scheme
with domain stalks are already proved in this project (see the entries below); Stacks has
`isRegularLocalRing_stalk_of_smooth_over_field`, `isReduced_of_smooth_over_field` and
`isNormal_iff_exists_iso_coproduct`, so those local proofs can be retired later in favour of
Stacks without changing any statement. Relative Spec (plan item 2) is not an open hypothesis
here: the project builds the relative spectra it uses itself (`Crystalline/ModuleVectorGroup.lean`,
`Reuse/RelativeAffineGlobalSectionsEquiv.lean`), so there is nothing to discharge; switching those
constructions to Stacks is optional. Curve Serre duality (plan item 8) is optional and
not bridged.


# Missing Mathlib infrastructure — regularity of smooth algebras (Va3 6.2.3 field `N`)

## Built here this round (not in the pinned Mathlib)

* **Localization at a prime commutes with quotients**:
  `A_p ⧸ I·A_p ≃+* (A ⧸ I)_{p/I}`
  (`RequestProject/Foundations/LocalizationQuotientAtPrime.lean`).  Pinned
  Mathlib only has the version for the localization at the image of a *maximal*
  ideal of a base ring (`IsLocalization.AtPrime.equivQuotientMapMaximalIdeal`).
* **Smoothness of the fibre over a quotient of the base**: `A ⧸ IA` is smooth
  over `O ⧸ I` (`RequestProject/Foundations/SmoothOverDVRRegularStalks.lean`).
  Mathlib has base change of smoothness for tensor products only.
* **Regularity of the local rings of a smooth algebra over a discrete valuation
  ring**, both cases (generic and special fibre), and its scheme-level form
  (`RequestProject/Conditional/Va3SmoothStalksRegular.lean`).

## Closed on 2026-09-15 (was: still absent)

* **Regularity of the stalks of a smooth algebra over a field**
  (`SmoothFieldFiberRegularStalksInput`) is now proved in
  `RequestProject/Foundations/StandardSmoothRegular.lean`, through the Jacobian
  independence criterion of
  `RequestProject/Foundations/JacobianIndependence.lean` and the regular-quotient
  induction of `RequestProject/Foundations/RegularQuotientIndependent.lean`.
  Pinned Mathlib has neither the Jacobian criterion nor regular local rings.
  The original description of the gap follows.

* **Regularity of the stalks of a smooth algebra over a field**
  (`SmoothFieldFiberRegularStalksInput`).  This is the Jacobian criterion: for a
  standard smooth presentation with invertible jacobian, the `c` defining
  equations must be shown independent in the cotangent space of the local ring,
  so that the quotient of the (regular) localized polynomial ring by them is
  again regular.  The ported closure in
  `RequestProject/External/FLT/SmoothRegular/` reduces the input to this
  standard-smooth case and settles the étale, artinian-reduced and
  polynomial-ring cases.

This is now the *only* hypothesis of
`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_smoothFieldInput`.

# Missing Mathlib infrastructure — normal scheme components (Va3 6.2.3 field `N`)

## Built here this round (not in the pinned Mathlib)

* **A locally noetherian scheme with domain stalks is the disjoint union of
  integral schemes** (`RequestProject/Foundations/NormalSchemeComponents.lean`).
  Pinned Mathlib has no normal-scheme predicate at all
  (`Mathlib/AlgebraicGeometry/Normalization.lean` is *relative* normalization),
  no statement that irreducible components of such a scheme are open, and no
  local-connectedness instance for schemes.
* **Density of the invertibility locus of a base nonzerodivisor in a flat
  algebra** (`RequestProject/Foundations/FlatGenericDensity.lean`), the affine
  form of "a flat scheme over a discrete valuation ring has dense generic fibre".
* **Grouping of the components along a morphism to a coproduct of schemes**
  (`RequestProject/Foundations/GenericClopenGrouping.lean`).  Mathlib provides
  the coproduct of schemes with `sigmaMk` and `disjoint_opensRange_sigmaι`, but
  nothing about factoring a morphism from a dense open part through a clopen
  decomposition of the ambient scheme.

## Still absent

* Regular local rings, hence "regular ⇒ normal ⇒ domain stalks" for Va3's
  healthy regular test schemes.
* The globalisation of that affine density statement to non-affine schemes
  ("flat over a discrete valuation ring ⇒ the generic fibre is dense").

These two are exactly the remaining hypotheses of
`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass`.

# Missing Mathlib infrastructure — field-base integrality completion (M-CRYS 6R)

## Built here this round (not in the pinned Mathlib)

* **A smooth algebra / scheme over a field is reduced**
  (`RequestProject/Verified/SmoothOverFieldReduced.lean`).  Mathlib has
  `Algebra.Smooth`, `Algebra.Etale`, `Algebra.Smooth.flat` and
  `Algebra.Etale.iff_exists_algEquiv_prod`, but no statement that a smooth
  algebra over a field is reduced, and no regular-local-ring theory at all
  (`rg "RegularLocalRing"` finds nothing), so the usual "smooth ⇒ regular ⇒
  reduced" route is unavailable.
* **`Γ(X,O_X)` is a field for a connected reduced scheme universally closed over
  a field** (`RequestProject/Verified/ConnectedReducedGlobalSectionsField.lean`).
  Mathlib has `AlgebraicGeometry.isField_of_universallyClosed`, but only for an
  **integral** scheme; the version needed here trades integrality for
  "reduced + connected", which is what an abelian scheme actually supplies.
* **A connected reduced scheme has only the trivial idempotent global sections**;
  Mathlib relates idempotents to clopens only in the affine/`OpenImmersion`
  setting.
* **Connectedness of the total space from a connected geometric fibre over a
  field base.**  Mathlib's `Mathlib/AlgebraicGeometry/Geometrically/` provides
  `GeometricallyReduced`, `GeometricallyIrreducible` and `GeometricallyIntegral`
  for morphisms, but there is **no** `GeometricallyConnected`.

## Still absent (and deliberately not built)

* `Smooth f → GeometricallyReduced f` / `→ GeometricallyIntegral f`.  Mathlib's
  descent lemmas (`GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian`,
  `GeometricallyIntegral.isIntegral_of_isLocallyNoetherian`) take geometric
  reducedness/integrality of the morphism as **input**; nothing produces it from
  smoothness.
* Regular local rings, local irreducibility, and "connected + locally irreducible
  ⇒ irreducible".
* **NOT a gap, a falsehood**: "connected + reduced ⇒ irreducible" is false
  (`Spec k[x,y]/(xy)`), and is guarded against in
  `RequestProject/Audit/AbelianFieldIntegralityCompletionGuards.lean`.

# Missing Mathlib infrastructure — tame finite étale invariants

## Built here this round (not in the pinned Mathlib)

* **Invariants of a tame finite group action on an étale algebra are étale**, over an
  arbitrary commutative base ring.  Mathlib has `FixedPoints.subalgebra`,
  `Algebra.IsInvariant` and the theory of étale algebras, but no statement that `B^G` is
  étale when `B` is étale, `G` is finite and `|G|` is invertible.  Proved in
  `RequestProject/Verified/TameInvariantEtale.lean` as
  `VasiuICM.Verified.etale_fixedPoints_of_tame`.
* **Invariants commute with arbitrary base change for a tame finite action.**  Proved in
  `RequestProject/Verified/TameInvariantBaseChange.lean`
  (`VasiuICM.Verified.baseChangeMap_injective`,
  `VasiuICM.Verified.range_baseChangeMap_eq_fixed`) and packaged as an algebra isomorphism
  in `RequestProject/Verified/TameInvariantFieldFibre.lean`
  (`VasiuICM.Verified.baseChangeEquivFixedPoints`).
* **A subalgebra of an étale algebra over a field is étale**, and hence the invariants of
  any group of automorphisms of an étale algebra over a field are étale
  (`RequestProject/Verified/TameFiniteEtaleInvariantFieldBase.lean`).
* **The Reynolds retraction over an arbitrary base**, giving flatness, module-finiteness
  and finite presentation of `B^G` (`RequestProject/Verified/TameInvariantRetract.lean`,
  `VasiuICM.Verified.finitePresentation_fixedPoints_of_isUnit_card`).
* **A fibrewise criterion for formal unramifiedness**: a module-finite algebra of finite
  type whose residue-field fibres all have vanishing Kähler differentials is formally
  unramified (`VasiuICM.Verified.formallyUnramified_of_residueField_fibres`).  Mathlib has
  the ingredients (`Module.support_eq_empty_iff`,
  `Module.mem_support_iff_nontrivial_residueField_tensorProduct`,
  `KaehlerDifferential.tensorKaehlerEquivBase`) but not the criterion.

## Still absent

Effectivity of fppf descent for affine morphisms (Stacks 0246 / 02L5), descent of finite
presentation along a faithfully flat tower (the algebraic layer of Stacks 02VM), and the
completed-local smoothness criterion.  Tame finite étale invariants are no longer on this
list.

# Missing Mathlib infrastructure — complete-local / localized-invariants update

## Built here this round (not in the pinned Mathlib)

* **Surjectivity of a local homomorphism of complete Noetherian local rings from
  residue-field and cotangent surjectivity.**  The pinned Mathlib has `IsAdicComplete`,
  `IsHausdorff`, `IsPrecomplete` and Nakayama
  (`Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson`), but no packaged
  Cohen/Nakayama surjectivity theorem.  Proved in
  `RequestProject/Verified/CompleteLocalNakayamaSurjectivity.lean` as
  `VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent`.
* **Localization of invariants of a finite group action, with no domain hypothesis.**
  Mathlib has `Algebra.IsInvariant` but no statement that it is preserved by
  localization.  Proved in
  `RequestProject/Verified/LocalizedTameInvariantUnconditional.lean` as
  `VasiuICM.Verified.isInvariant_localizedAdjacentAction`.

## Still absent

Unchanged: effectivity of fppf descent for affine morphisms (Stacks 0246 / 02L5), descent
of finite presentation along a faithfully flat tower (the algebraic layer of Stacks 02VM),
the completed-local smoothness criterion, and tame finite etale invariants.

# Missing Mathlib infrastructure — round M-CRYS 6P update

## Built here this round (not in the pinned Mathlib)

* **The fibre product of commutative group schemes over a base**, as an actual
  commutative group scheme.  The pinned Mathlib has scheme-theoretic pullbacks
  and the notion of a group object, but no construction of the group structure
  on `B ×_A E` for two homomorphisms of commutative group schemes.  Built in
  `RequestProject/Crystalline/FibreProductGroupObject.lean` and
  `RequestProject/Crystalline/GroupSchemeFibreProduct.lean` by representability
  of the fibre-product functor of points; the projections and the lifts are
  proved to be homomorphisms.
* **Pullback of an extension of commutative group schemes along a homomorphism
  of the base**, its functoriality, and the trivialisation of an extension after
  pulling it back along its own projection
  (`RequestProject/Crystalline/VectorExtensionPullback.lean`).  See
  `PULLBACK_VECTOR_EXTENSION_REPORT.md`.

## Still absent: only effectivity

With the pullback and the descent datum now available (items 2 and 3 of
`CONTRACTED_PRODUCT_SPLIT_REPORT.md` §4), the *only* remaining general
obstruction to the contracted product for `A` is **effectivity of fppf descent
for affine morphisms** (Stacks 0246, with descent of affineness, Stacks 02L5),
which the pinned Mathlib does not provide; see the round-6H entry below.

# Missing Mathlib infrastructure — round M-CRYS 6H update

## Built here this round (not in the pinned Mathlib)

* **Flatness of affine space over its base**, `Flat (𝔸(n; S) ↘ S)`.  The pinned
  Mathlib has `IsAffineHom`, `Surjective` and (for finite `n`)
  `LocallyOfFinitePresentation` for `𝔸(n; S) ↘ S`, but no flatness instance.
  Proved in `RequestProject/Crystalline/VectorGroupFlatCover.lean` as
  `AlgebraicGeometry.AffineSpace.instFlatOverBase`, from flatness of the
  polynomial algebra over `ℤ` and stability of flatness under base change.
* **Affineness, flatness, surjectivity and local finite presentation of the
  structure morphism of a (locally) vectorial group scheme**, transferred from
  affine space by `IsZariskiLocalAtTarget`.

## Still absent, and now the single general obstruction to the contracted product

* **Effectivity of fppf/fpqc descent for affine morphisms of schemes**
  (Stacks 0246, with descent of affineness, Stacks 02L5).  The pinned Mathlib
  descends *modules* along a faithfully flat ring map (comonadicity of extension
  of scalars, `Mathlib/Algebra/Category/ModuleCat/Descent.lean`) but has no
  effectivity statement for descent data of schemes or of affine morphisms.  It
  is exactly what is needed to pass from the split contracted product of round
  6H to the general one; see `CONTRACTED_PRODUCT_SPLIT_REPORT.md` §4.
* **Flatness and local finite presentation are fppf-local on the source**
  (Stacks 02VL, 02VM).  Stacks 02VL is proved (round 6K,
  `AlgebraicGeometry.Flat.of_comp_of_surjective`).  For Stacks 02VM the geometry
  is proved (round 6N,
  `AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent`)
  and the residual gap is purely algebraic: descent of finite presentation along a
  faithfully flat **tower** `A → B → C`.  The pinned Mathlib has only the
  base-change form
  (`Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat`)
  and no approximation theory (EGA IV 8) with which to derive the tower form; see
  `LFP_FPPF_LOCAL_ON_SOURCE_AUDIT.md`.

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

## Coherent `H¹` for abelian schemes (2026-08-19, round M-CRYS 6G)

The pinned Mathlib has **no** quasi-coherent sheaves, **no** relative `Spec` for
sheaves of algebras, **no** higher direct images `R^i f_*`, no `EnoughInjectives`
for `AlgebraicGeometry.Scheme.Modules`, and no cohomology-and-base-change theorem.
Consequently `R¹f_*O_A` cannot be constructed there, and the coherent input of
Mazur–Messing enters this repository only as the narrow classification interface
`ExtVecNaturalRepresentationLF` (see
`ABELIAN_VECTOR_EXTENSION_H1_SOURCE_AUDIT.md`).

What *was* constructible from the pinned tree, and is now built here: the vector
group `V(M) = Spec Sym_R(M)` of a module over an affine base, with its functor of
points, and — for `M` finite free — the proved identification with the
affine-space group `𝔸(n; Spec R)`.  Still missing, and recorded as open: the
base-change identity `V(M) ×_{Spec R} Spec R_f ≅ V(M_f)` needed to treat a
finitely generated projective `M`.

## Available in pinned Mathlib — local freeness of finite projective modules (M-CRYS 6G-R)

Round 6G-R needed a basic-open cover of `Spec R` trivializing a finitely
generated projective `R`-module.  The pinned Mathlib supplies this without any
new development:

- `Module.finitePresentation_of_projective` — a finite projective module over a
  commutative ring is finitely presented;
- `Module.freeLocus_eq_univ_iff` — the free locus of a finitely presented module
  is everything exactly when the module is projective (in the relevant form);
- `Module.FinitePresentation.exists_free_localizedModule_powers` — freeness of a
  localization at a prime propagates to a localization away from an element;
- `Ideal.exists_le_maximal`, together with
  `AlgebraicGeometry.Scheme.affineOpenCoverOfSpanRangeEqTop`, converts the
  resulting pointwise statement into an actual finite affine open cover.

What is *not* in the pinned Mathlib, and had to be built here, is the
compatibility of the vector group `V(M) = Spec Sym_R(M)` with base change as an
actual isomorphism of group schemes; see
`RequestProject/Crystalline/ModuleVectorGroupBaseChange.lean`.

## Round M-CRYS 6Q — descent

### Built here (not in the pinned Mathlib)

* **Effective faithfully flat / flat descent for modules.**  Mathlib has the
  *comonadicity* of extension of scalars along a faithfully flat ring map
  (`comonadicExtendScalars`, `Mathlib/Algebra/Category/ModuleCat/Descent.lean`),
  whose module docstring records effectivity of descent as a `TODO`, and
  descent of *properties* of ring maps
  (`RingHom.FaithfullyFlat.codescendsAlong_bijective` and friends).  It does not
  produce the descended module.  Proved in
  `RequestProject/Verified/FlatModuleDescent.lean` as
  `VasiuICM.FlatDescent.DescentDatum.equiv`.
* **Effective flat descent for commutative algebras**, in the same module
  (`AlgebraDescentDatum.algEquiv`), and the affine scheme-level corollary over
  an affine base in `RequestProject/Crystalline/AffineEffectiveDescent.lean`.

### Still absent from the pinned Mathlib (and from this project)

* **Descent of affineness along an fpqc cover** (Stacks 0246).  Mathlib's
  `DescendsAlong` library (`AlgebraicGeometry/Morphisms/FlatDescent.lean`)
  covers universally closed / open / injective, isomorphisms and open
  immersions, but not `IsAffineHom`.  Its classical proof needs effective
  descent of quasi-coherent algebras together with relative `Spec`.
* **Relative `Spec`** of a quasi-coherent sheaf of algebras.
* **Effective descent for affine schemes over a non-affine base**: the gluing of
  the local descended affine schemes over an affine open cover.  Mathlib has
  `Scheme.GlueData` and `AlgebraicGeometry.RelativeGluing`, so this is
  constructible, but it is not done.
* **Descent of finite presentation along a faithfully flat tower** (the
  algebraic layer of Stacks 02VM), unchanged from round 6N.


## 2026-10-18: actual global principal-part residue boundary

Six checked local milestones now identify actual global positive-divisor principal parts with literal identity-stalk fraction/Taylor residues and prove the normalized off-identity overlap equation. Four import-only compatibility changes support the 178-module focused closure. The global Kaehler frame is constructed; a separate translation-invariance theorem is not exported.

Still OPEN: global residue vanishing, the proper smooth-curve trace on the original carrier, local-residue/connecting-map compatibility, and the residue-zero lifting (Mittag-Leffler) converse. No full-repository or CI pass is claimed. See [the checked source audit](verification/actual-global-principal-parts-20261018/README.md) and [the direct trace reduction](verification/actual-global-principal-parts-20261018/DIRECT_RESIDUE_REDUCTION.md).
