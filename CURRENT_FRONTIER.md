# Current Frontier

**Roadmap:** Revision 5.9, updated 2026-09-02.

## Target Status

```text
K-IMP   complete (conditional implementation)
K-CERT  open
M0-T    open
M1      open
```

M1 is a nonvacuity test on the modular adjoint type `A1`; it is not the full
`D_n^H` theorem. No modular `Va3Lemma623SourceData` has been constructed, so
there is still no invocation of `actualTargetMSpine` on an honest witness.

```text
HonestM1Witness anti-vacuity clauses: 12 / 14
Va3Lemma623SourceData fields proved at modular indices: 0 / 17
```

## Closed Edges

The following are no longer frontier items:

- all nine compact-open cover/adjoint/target levels at `p`, away from `p`, and
  in the finite adeles;
- all required level-map compatibilities;
- fppf descent of smoothness through the scheme-level statement;
- fixed integral `GL2`, `GL2 x G_m`, and represented `PGL2` models;
- direct flatness and generic-fibre-isomorphism carriers for those models,
  including `FixedStandardIntegralModelAtP.representedPGL2`;
- removal of `IntegralModelAtP.modelReductive` and every production use of the
  legacy `AffineGroupHopf.IsReductive` predicate from the modular Hodge-cover
  path;
- removal of the `HEq`-fitted modular reductive-closure and good-embedding
  predicates; the production constructor now applies Va3 Corollary 5.8.6 to
  the exact constructed context and derives good embedding from perfectness,
  the prime bound, and an explicit source closure premise;
- explicit weighted-root-generation proofs for integral `GL2`, integral
  `GL2 x G_m`, integral represented `PGL2`, and rational represented `PGL2`;
- explicit Laurent presentations of both principal charts of `GL2 -> PGL2`,
  finite-cover descent of faithful flatness, and the canonical represented
  adjoint-quotient fppf theorem;
- removal of the caller-supplied adjoint fppf theorem from the modular
  constructors and M1 root;
- the caller-supplied rational adjoint reductivity input `R`;
- elaboration and focused build of `M1Production`;
- indexing of the twelve proved modular anti-vacuity clauses into
  `M1Production.modularHonestM1Witness`.
- construction of the generic scheme-theoretic image of the standard modular
  embedding and its integral extension-contraction closure;
- proof that both image and closure Hopf ideals are zero, so the represented
  closure is the whole fixed `GL2/Z_(p)` model, together with the explicit
  coordinate bialgebra equivalence.
- proof that this exact closure is smooth and has connected fibres after every
  field-valued base change, using the localized polynomial presentation of
  `GL2` and transport through the exact closure equivalence.
- the actual integral source-facing rank-one presentation of standard
  `GL₂/ℤ_(p)`, including its torus, opposite roots, coordinate-ring
  closedness, weights, principal-cell generation, and coroot identities, in
  `StandardModularIntegralA1Presentation`, together with exact
  scalar-extension compatibilities for the torus, both opposite roots, and
  the coroot; this is a Gate 3B prerequisite and not a reductivity
  certificate.
- the actual integral coroot cocharacter `t ↦ (t,t⁻¹)` inside that represented
  rank-two torus, with coordinate formula `(a,b) ↦ T^(a-b)`, surjective
  coordinate map, and literal factorization through the ambient diagonal
  `GL₂` torus.  `M1Production` consumes all three statements at the exact
  `IntLocalizedAt p hp` presentation.
- the reduced Mathlib type-`A1` `RootDatum` on the actual character and
  cocharacter lattices `Fin 2 → ℤ`, with perfect dot pairing, roots and
  coroots `±(e₀-e₁)`, reflection stability, and reducedness.  The positive
  coroot evaluation is identified with the represented cocharacter formula
  and consumed by `M1Production`; the genuine reductivity bridge remains
  open.
- the integral principal-open big-cell equivalence for the actual represented
  `GL₂` coordinate algebra, induced by
  `GL2SplitReductive.bigCellPullback` and proved by explicit inverse formulas
  on `U⁻ × T² × U⁺`.  Both localization/tensor composites are checked in
  `StandardModularIntegralGL2BigCell`, and `M1Production` consumes the exact
  `IntLocalizedAt p hp` specialization.  This is a Gate 3B prerequisite, not
  a reductivity certificate.
- the two-principal-open cover of that same integral model: the upper-left
  and lower-left universal coordinates generate the unit ideal because
  `det = a*d - b*c` and the represented determinant is a unit.
  `StandardModularIntegralGL2BruhatCover.upperLeft_lowerLeft_span_eq_top`
  proves `D(a) ∪ D(c) = GL₂`, and `M1Production` consumes the exact
  `IntLocalizedAt p hp` specialization.
- the actual Weyl-translated second Bruhat chart:
  `StandardModularIntegralGL2BruhatSecondChart.weylLeftTranslationEquiv`
  is pullback by left multiplication with the represented root-built Weyl
  point, sends `a` exactly to `c`, and induces
  `secondBigCellAlgEquiv : O(GL₂)[c⁻¹] ≃ O(U⁻ × T² × U⁺)`.
  Its algebra-map formula and exact `IntLocalizedAt p hp` specialization are
  consumed by `M1Production`.
- smoothness of the exact fixed `GL₂ × G_m` target integral model, proved on
  its Laurent-polynomial tensor-product coordinate algebra in
  `StandardModularToricTargetGeometry` and consumed by
  `M1Production.modularTargetIntegralModel_isSmooth`.
- an explicit bialgebra equivalence from each actual field-valued closure
  fibre to standard represented `GL2` over that same field.
- the actual determinant morphism and scheme-theoretic determinant kernel
  `SL2/K` over every fibre field, transported as a closed subgroup of the
  exact represented closure fibre.
- explicit determinant-one factorizations of both standard opposite roots
  through that represented `SL2/K`, transported again as represented root
  morphisms into the exact closure-fibre `SL2` at every field-valued fibre.
- the represented coroot `G_m → SL2/K`, `t ↦ diag(t,t⁻¹)`, its exact
  algebra-valued point formula, and the Weyl/coroot identity inside the actual
  represented `SL2`; the coroot and identity are transported to the exact
  closure-fibre determinant-one subgroup at every dependent field index.
- both weight-`±2` coroot-conjugation identities for the upper and lower
  represented roots, proved for every commutative algebra and transported into
  the exact dependent closure-fibre determinant-one subgroup.
- the opposite-root Gauss decomposition on the principal unit locus
  `D(1 + uv)`, proved by direct matrix calculation in represented `GL2` and
  `SL2` and transported into the exact dependent closure-fibre `SL2`.
- arbitrary-point `U⁻ T U⁺` factorization on the principal locus where the
  upper-left matrix entry is a unit, with determinant one derived from the
  scheme-theoretic kernel and the factorization transported to the exact
  dependent closure-fibre `SL2`.
- actual full-level lattice saturation and strong-approximation factorization:
  for every represented `g : GL₂(A_f)`, an actual `q : GL₂(ℚ)` and an actual
  `k : GL₂(A_f)` in the finite-adelic integral subgroup satisfy `qk = g`.
- represented point-level packaging of that factorization:
  `exists_rationalGL2_mul_standardLevel` constructs the exact `q` and exact
  `k : standardModularCoverFiniteAdelicLevel.subgroup` for every represented
  finite-adelic point.
- quotient-level full-level reduction: every actual
  `ComplexShimuraPoints standardModularCoverFiniteAdelicLevel.subgroup` class
  has an actual `HodgeDomain` representative with finite-adelic coordinate
  `1`, via `fullLevel_identity_representative`.
- exact quotient-level reduction: the level-restricted rational Hodge setoid
  and its `RationalHodgeQuotient` are equivalent to the represented full-level
  `ComplexShimuraPoints` through `fullLevelRationalHodgeEquiv`; the finite
  adelic membership condition is part of the proved relation.
- the first exact point-level period coordinate on the represented modular
  Hodge domain: its lower-left coefficient is nonzero, the period satisfies
  its eigenvector equation, and its imaginary part is nonzero, consumed by
  `M1Production.modularHodgePeriod`.
- rational Möbius covariance of that period under the actual represented
  `rationalToRealGL2` conjugation action, consumed by
  `M1Production.modularHodgePeriod_rationalConjugation`.
- exact finite-level stabilizer theorem: the normalized rational Hodge
  relation is precisely conjugation by the actual represented points induced
  by `GL₂(ℤ)` matrices, consumed by
  `M1Production.modularRationalHodgeRel_iff_exists_integralMatrixPoint`.
- actual elliptic period object at every represented Hodge point:
  `StandardModularEllipticLattice` constructs the non-real `PeriodPair` with
  periods `1` and `period J`, its integral period lattice, and an explicit
  denominator-scaled lattice equivalence for every represented integral matrix;
  these are consumed by `M1Production.modularHodgePeriodPair`,
  `modularHodgePeriodLattice`, `modularHodgePeriodLattice_scaled_mem`, and
  `modularHodgePeriodLattice_scaled_mem_iff`, with the corresponding
  set-level preimage equality also consumed by
  `modularHodgePeriodLattice_scaled_preimage_eq`.
- construction of the actual homothety quotient of represented complex period
  lattices, with setoid laws and exact invariance of the attached modular
  period-lattice class under every represented `GL₂(ℤ)` point, in
  `StandardModularEllipticLatticeModuli` and consumed by `M1Production`;
- descent of that actual period-lattice class through the exact normalized
  rational Hodge quotient and transport to the represented full-level complex
  quotient, proved in `StandardModularPeriodLatticeQuotient` and consumed by
  `M1Production`;
- exact point-level period-coordinate equivalence: the represented Hodge
  domain is equivalent to the subtype of non-real complex numbers via
  `M1Production.modularHodgePeriodEquiv`, with an explicit inverse matrix and
  both inverse laws proved in `StandardModularPeriodCoordinate`;
- the represented short Weierstrass equation from the actual period-pair
  invariants, its exact discriminant formula, and the actual `℘`-point
  equation away from the represented period lattice, proved in
  `StandardModularPeriodWeierstrass` and consumed by `M1Production`;
- the exact production iff reducing ellipticity of that model to
  nonvanishing of `g₂ ^ 3 - 27 * g₃ ^ 2`; the classical rank-two lattice
  nonvanishing theorem remains open; the local theorem that an off-lattice
  `℘`-value cannot be a repeated cubic root is now proved, and all three
  represented half-period values are proved simple at the exact period pair;
  algebraically, vanishing of that discriminant now forces any two of those
  simple branch values to coincide, by
  `weierstrassP_halfPeriod_values_eq_of_delta_eq_zero`;
- the exact contrapositive interface that separation of the first two
  represented half-period values implies discriminant nonvanishing, exposed
  by `weierstrassP_delta_ne_zero_of_halfPeriod_value_ne` and consumed at the
  modular indices by
  `M1Production.modularPeriodPair_delta_ne_zero_of_halfPeriod_value_ne`;
- the three represented nonzero half-period points are now proved pairwise
  distinct modulo the exact period lattice by
  `M1Production.modularPeriodPair_halfPeriod_points_pairwise_distinct_mod_lattice`;

- actual object-level source-faithful split rank-one data at every exact
  represented closure fibre, including the transported torus, opposite roots,
  weights, ideal-generation proof, coroot, and algebra-valued rank-one
  identities.
- point-level identification of the represented generic embedding, after the
  exact base-change and fixed `GL2` coordinate maps, with
  `ModularCurveGoodLattice.symplecticEmbedding` at every `p`, `hp`.
- the complete split type-`A1` presentation theorem for the exact represented
  integral closure, using smoothness, connected fibres, and the complete root
  datum at every field base change; no independent reductivity conclusion is
  claimed;
- removal of the malformed universal Va3 6.5.1.1(b) premise based on a
  caller-selected, potentially non-derived closed subgroup.
- the dependent Gate 3B carrier repair: the exact target unramified-model
  certificate is stored at the dependent target and filled internally by the
  modular constructor, alongside the exact hyperspecial integral-points
  equality;
- the Gate 3C based-rank-two hardening: the actual carried module, basis, and
  perfect alternating form feed the represented `GSp₂ ≅ GL₂` coordinate
  equivalence consumed by `genericMap`;
- the fine-level prerequisite: `ModularPrincipalLevelIndex p` carries
  `N >= 3` and `Nat.Coprime N p`; the production cover, adjoint, and target
  use the compact-open level at `N = 3`; and the exact cover level has proved
  all-conjugates rational torsion-freeness at the canonical-model index;
- the arbitrary-special-point producer at the exact canonical-model index:
  `StandardModularCanonicalModel.specialPair` uses the actual rational
  centralizer inclusion, proves universal point-map injectivity, and proves
  torus-fixedness of the Hodge point from commutativity after real scalar
  extension;
- the fixed nonzero affine level-three scheme
  `StandardModularFineLevelThreeScheme.scheme`, its universal elliptic
  Weierstrass family, and two distinct universal sections satisfying both the
  curve equation and the three-division polynomial.

## Highest-Leverage Edge

Gates 3B and 3C and the fine-level migration are closed. The production
boundary consumes the actual generic comorphism, its kernel, and contraction
for every faithfully flat integral base and actual based free rank-two module
with perfect alternating form. The former identity-map image and aggregate
certificate have been removed.

The controlling edge is Gate 3D/3E at the fixed index
`StandardModularCanonicalModel.principalComplexIndex p hp
  (ModularPrincipalLevelIndex.three p hp five_le_p)`: prove that the now-fixed
affine scheme and its two universal sections represent the required
full-level-three elliptic moduli problem, starting with fibrewise exact order
and the basis property, and identify its complex points with the exact adelic
quotient. Then prove algebraic Hecke equivariance across principal levels,
reciprocity for every relevant special pair, and uniqueness up to unique
isomorphism. This must make the modular generic scheme independent of
`ModelGeometryBoundary.genericShimuraVariety`.

The special-point prerequisites have advanced: the represented Hodge morphism
is now a Hopf morphism, the rational and real centralizer tori are identified
with the associated quadratic field and `C^×`, the CM embedding is
constructed, the standard `Q(i)` comparison is proved, and every arbitrary
special Hodge point now gives an exact indexed `CanonicalModelSpecialPair`
fixed by its rational torus. These are inputs to all-special-pair reciprocity;
the reciprocity law and scheme-level canonical model are still open.

The local dependency scan found no Mathlib scheme-level modular-curve or
canonical-model existence theorem. The affine scheme and smooth family are
now constructed in project code, so the next implementation must prove their
moduli characterization and exact complex uniformization or consume one
narrowly indexed trusted classical theorem identifying that fixed object. It
must not turn the conclusion into a caller field or compare a newly named
object with the still-arbitrary boundary choice.

## Parked Canonical-Model Mathematics

The following full-level work remains valid supporting mathematics, but is no
longer the first production dependency.  The coarse `j`-line will not be the
bottom scheme of the later finite-etale production tower.

`StandardModularJLine` now constructs the rational affine `j`-line, identifies
its complex points with `C` equivariantly for `Aut_Q(C)`, and proves that these
points classify actual complex elliptic Weierstrass models up to variable
change.  The missing auxiliary full-level theorem is the actual analytic/adelic
uniformization from the full-level modular double quotient to this `j`-line,
including Hecke compatibility and uniqueness.  Canonical reciprocity must
eventually cover every relevant special pair, not only the standard CM point. The
full-level lattice reduction and its identity-coordinate quotient consequence
are now proved, including the exact equivalence
`fullLevelRationalHodgeEquiv` with the level-restricted rational Hodge
quotient, and the represented Hodge domain now has an actual non-real period
coordinate, whose rational Möbius covariance is now proved at the actual
 represented points.  The exact rational Hodge setoid now also carries an
 actual quotient of the represented period lattices by nonzero complex
 homothety, and the attached class is invariant under the exact represented
 `GL₂(ℤ)` action; that class has now been descended to the exact rational
 Hodge quotient and transported to the full-level quotient.  The remaining
 boundary is the classical comparison of that lattice quotient with the
 actual complex elliptic Weierstrass moduli, followed by `j`-descent and the
 analytic canonical-model and uniformization construction.

The first actual short Weierstrass equation attached to the represented
period pair is now available.  Its discriminant is exactly
`g₂ ^ 3 - 27 * g₃ ^ 2`, and the represented `℘`-parametrization satisfies the
equation away from the lattice.  The nonvanishing theorem for this expression
is still the precise analytic boundary; it must be proved before the object
can be placed in `ComplexEllipticModel`.  A genuine local step is now checked:
`weierstrassP_value_not_repeated_root` rules out repeated cubic roots at
off-lattice values, and
`M1Production.modularPeriodPair_halfPeriod_cubic_roots_simple` consumes the
corresponding simplicity theorem for all three represented half-period values
at the actual represented period pair.  The remaining global step is their
pairwise branch-value separation (equivalently, the rank-two lattice
nonvanishing theorem).  The new algebraic theorem
`weierstrassP_halfPeriod_values_eq_of_delta_eq_zero` proves the exact
contrapositive target shape: if the discriminant vanished, the first branch
value would equal the second and third.  Local simplicity alone does not prove
that separation, and distinctness of the underlying two-torsion classes does
not prove it either.  The exact algebraic converse interface is now exposed:
separation of the first two actual half-period values implies that the
displayed discriminant is nonzero, but the separation theorem itself remains
the missing global fiber/degree result.

The full-level reduction is now complete across
`StandardModularFullLevelLattice` and `StandardModularFullLevelSaturation`:
every actual `g : GL₂(A_f)` gives a full `ℤ`-lattice, an extended rational
basis, an actual `q : GL₂(ℚ)`, and an actual integral adelic factor `k` with
`rationalMatrixToFiniteAdeles q * k = g`.  The saturation module proves the
unit determinant of each exact local factor, constructs the genuine inverse
entries in the corresponding completion-integer rings, and packages both
matrix integrality conditions in `generalLinearTwoMatrixIntegral`.  This is a
closed prerequisite edge, and
`exists_rationalGL2_mul_standardLevel` transports it back to the exact
represented modular level subgroup.  It is not yet a canonical-model or M1
theorem.  The quotient reduction still leaves the rational Hodge quotient to
be identified with the actual complex `j`-line.

The point-level period coordinate is now an equivalence rather than only a
non-realness statement: `coordinateMatrix_period` reconstructs every actual
represented Hodge matrix, and `period_hodgePointOfPeriod` constructs its
actual conjugate for every non-real `τ`.  This does not supply the missing
nonvanishing lattice-discriminant theorem or identify period-lattice classes
with Weierstrass models.

The local interface is now source-faithful: the prime-local factor is built
using the canonical inverse of `PadicInt.adicCompletionIntegersEquiv ℤ P`, and
`rationalAdelicLatticeLeftFactorAt_toAdic` identifies its completion with the
actual entry of `g⁻¹q`.  The field lemma
`matrix_mulVec_div_by_of_mulVec_eq_mul` supplies the exact coordinatewise
division cancellation once the residue relation has been transported.  The
new theorem `rationalPrimeInverse_mem_adicCompletionIntegers_of_ne` proves
that the rational inverse of the distinguished prime is integral at every
other height-one completion, and
`integralMatrix_mulVec_div_prime_mem_at_ne` applies this to an arbitrary
entrywise-integral finite-adelic matrix and the divided natural residue
vector.  The distinguished-prime compatibility, division cancellation, actual
lattice placement, integral-basis contradiction, inverse integrality, and
global factorization are now all proved at the exact represented objects.

## Remaining Dependency Chain

The critical chain is:

1. construct the actual cover canonical model at the fixed coprime
   `H_p K^p(3)` index, with algebraic complex uniformization, Hecke
   equivariance, all-special-pair reciprocity, and uniqueness;
2. construct adjoint and target canonical models and their finite maps at the
   already installed exact fine levels;
3. construct the base/cover integral models and a nonconstant strong
   finite-etale tower tied to actual compact-open inclusions;
4. construct the `Va3Lemma623SourceData` chain
   `E, C, I, A, K, Q, H, R, P`;
5. prove the source clauses `N, SFF, T, G, V, F` and the healthy-regular
   restriction;
6. prove nontriviality of the resulting transfer and invoke
   `modularHonestM1Witness` and `actualTargetMSpine`.

The quotient-side Hecke part of item 1 is proved on actual objects:
`rightTranslateLevelEquiv` identifies the level-`K` quotient with the quotient
at `r⁻¹ K r`, `rightTranslateLevel_towerToLevel` proves that this is induced
from the full-tower action, and the three special-locus theorems prove Hecke
stability of the actual rank-two CM criterion. The arbitrary-special-point
rational and real CM tori and Hodge morphisms are also constructed. The
highest-leverage missing theorem is now the scheme-level fine modular curve
with the all-special-pair reciprocity law; the existing standard `Q(i)` Artin
reciprocity carrier alone cannot discharge it.

The open-and-closed conclusion in `V` is currently a source field. The public
endpoint must remain explicitly conditional until Va3 Remark 3.2.15 is proved
at the constructed objects.

## Semantic Debt

- `AffineGroupHopf.IsReductive` is still the misleading public name for flat
  weighted root generation without coroot or rank-one relations.
- `ModelGeometryBoundary.genericShimuraVariety` remains caller supplied and can
  ignore its group/datum/level indices.
- The existing canonical-model interfaces derive a Galois action from an
  algebraic complex-point equivalence, but no fixed scheme producer supplies
  algebraic Hecke maps, all-special-pair reciprocity, and uniqueness.
- The weak `FiniteLevelTower` is not indexed by actual compact-open
  inclusions; the production route must use the stronger finite-etale tower.
- `CorrectedPreabelianTransferData.actual_content` is not an anti-triviality
  certificate; `HonestM1Witness` is the relevant gate.
- The generic source constructor still supports arbitrary good-embedding
  boundaries for non-modular clients, but the modular M1 path fixes and proves
  its rank-two boundary internally.

## Verification Policy

Use `/private/tmp` probes and focused source checks. Build a named module only
when a downstream import needs its fresh `.olean`. The global audit/report
subsystem remains retired.
