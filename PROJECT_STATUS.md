# Project Status

**Modular endpoint with every input supplied, 2026-12-25.**
`modular_targetMSpine_independentGeneric` (`Vasiu/ModularTargetMIndependentGeneric.lean`) is the
endpoint `modular_targetMSpine_sourceFaithful` for `GL₂`, `p ≥ 5` and smooth test schemes with no
hypothesis left. Its generic scheme is the independently constructed rational moduli tower
`awayIndependentRationalLimitScheme p` with its own `GL₂(𝔸_f^p)`-action. M1 is **not** complete: that
this tower is the canonical model of the modular Shimura variety is not proved. The definition it has
to satisfy is now `CanonicalShimuraModel.IsCanonicalModel` (`Vasiu/ModularCanonicalModel.lean`):
holomorphic uniformization at every level, Hecke translations over `ℚ`, and reciprocity at every CM
point with the actual Artin map.

**Level-wise extension of the modular tower, 2026-12-25.** `ModularLevelwiseExtension`, the first
of the two open inputs of `modular_targetMSpine_sourceFaithful`, is proved for all smooth test
schemes (`Vasiu/ModularLevelwiseExtensionSmooth.lean`, no hypothesis left) and for every class of
locally noetherian flat normal test schemes (`Vasiu/ModularLevelwiseExtensionNormal.lean`). It uses
the DVR point extension of the full affine model and extension across codimension two; no Néron
model and no purity theorem occur. The generic identification with the modular Shimura variety and
its Hecke equivariance remain open, so M1 is not complete.

**Lean 4.37.0 and TauCeti, 2026-12-26.** The project is on Lean `v4.37.0` with Mathlib `b19a33d`
and depends on TauCeti `v4.37.0` (`8da081f`) through the bridge files `RequestProject/Bridge/TauCeti*.lean`.
About 110 files were ported, with no statement changed; see `docs/LEAN_4_37_MIGRATION.md`. On these
pins, `stage_isCanonicalModel_of_cmMainTheorem` (the generic fibre is the canonical model, given
the main theorem of complex multiplication with level, `CMMainTheorem`) compiles with the real
TauCeti Artin map and the standard axioms only. `CMMainTheorem` itself is open; its lemma groups
1, 2, 4a–4d and 5a are proved.

**Toolchain update, 2026-12-25.** The project moved from Lean/Mathlib `v4.28.0` to Lean
`v4.37.0-rc1` with Mathlib `6b934b0` (2026-12-02), through Mathlib `v4.31.0` and `v4.34.0`,
and now depends on AxiomMath/Stacks (`0fda226`) through the single bridge file
`RequestProject/Bridge/Stacks.lean`. No theorem statement was weakened; the porting changes
and the statement review are recorded in `docs/UPGRADE_2026-12.md`. The bridge discharges
`LocallyOfFinitePresentationIsFppfLocalOnSource` (Stacks 02VM) and the domain-stalk hypothesis
of `normalFlatGenericClopenExtension_smoothTestClass` (Stacks 056S), and makes fpqc descent for
affine morphisms (Stacks 0245, 02L5) available; see the top of `MATHLIB_GAPS.md`. The 68
historical-caller files (`docs/HISTORICAL_CALLERS_EXCLUDED.md`) are not built and wait for
migration. M1 and Target M remain open.

**Controlling update, 2026-11-20 (supersedes the M1-endpoint statements below).**
The public M1 / Target-M specification is now
`RequestProject/Vasiu/TargetMSourceFaithful.lean` (`TargetMSourceFaithfulInput`
built on `FullPrimeToPICM`); the legacy `TargetMSpine` / `M1Production` path
discussed below is superseded and is not the M1 endpoint. Honest status:
the modular GL2 prime-to-p tower is now an actual `FullPrimeToPICM`
(`RequestProject/Vasiu/ModularFullPrimeToPICM.lean`, `modularFullPrimeToPICM`)
feeding `TargetMSourceFaithfulInput` via `modular_targetMSpine_sourceFaithful`;
its only remaining inputs are the open hypotheses `ModularLevelwiseExtension`
(good reduction at full prime-to-p level) and the generic identification with
the actual Shimura variety and its Hecke equivariance; `HealthyRegularTestClass` is a structure with a free
`IsHealthyRegular` predicate. Its production carriers use only
`smoothTestClass`; the source-faithful class `healthyRegularTestClass`
(`RequestProject/Conditional/HealthyRegularScheme.lean`, Va3 3.2.1) exists
but is conditional on Faltings' theorem and is not yet used by any carrier.
`AffineGroupHopf.IsReductive` is the weak root-generation predicate; the
stronger `IsSplitReductiveSGA3` is in
`RequestProject/Concrete/ReductiveGroupSchemeSGA3.lean`. `PDivisibleGroup`
carries no p-divisibility; use `PDivisibleGroup.IsBarsottiTate`. M1 and
Target M remain open. For milestone status see `TASK_STATE.md` and
`CURRENT_FRONTIER.md` (cutoff M1916 plus later checked repairs).

**Controlling update, 2026-09-24.** Response to
`docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`; details in `TASK_STATE.md`.
Tier A of the audit's plan (claims match code) is merged and completed: the external
Tier A archive was reviewed against pinned Lean/Mathlib `v4.28.0`, its Tier A fixes were
merged, and its edits written for a newer Mathlib (which do not compile here) and its
out-of-scope import narrowing were not. Tier B has started: the corrected predicates
(`IsFiniteLevelOfICM`, extension property on the all-level object), the corrected M1
target `TargetMConclusionSourceFaithful`, the corrected GST 8.2.4 statement, and the true
split form of the S1 descent. The spine's inputs still carry the finite-level predicate,
so the M1 endpoint is still not instantiable with real data. Tier C item 5 is closed: the
limit of an affine étale tower is flat and surjective over each level, and
`realizationBelow` no longer assumes it. Tier D has groundwork only (extensible pairs and
the statement of Va3 3.2.3.2 a)). K-CERT, M1 and Target M remain open.

Second round, same day: the pro-étale clause of Va3 3.2.3 2) is now a theorem of the
limit clause and the finite étale tower (flatness of limits of towers with affine
transitions, surjectivity by Stacks 01Z2), at every level below the base level. It and
the flatness of `𝓜` are no longer carrier fields, so the K-CERT residual has nine
clauses. The production's finite member satisfies the corrected ambient clause without
the finite-level extension property `hep`; the live spine does not consume that yet.
Labeling findings N01–N03, N07, N09, N12–N14 of the second 2026-09-20 audit are fixed.

Third round, same day: the extension property now ascends to relative normalizations
(Va3 3.2.3.1 5)), proved from Mathlib's normalization universal property for test classes
integrally closed in their generic fibres (the smooth class included). Consequently the
Hodge-cover and target models get their corrected clauses from the base model's, and the
corrected Va3 6.2.3 transfer theorem reduces to its geometric content. For the modular
pilot the extension-property content comes from the carrier alone. The geometric content
itself is still produced only through the old finite-level inputs.

Process correction: commit `c815593` records a whole-project `lake build`, contrary to
`AGENTS.md`; the "no whole-project build" line of the 2026-09-21 update below refers to
that checkpoint only. This session built only Mathlib itself (the prebuilt cache hosts
are blocked by the network policy) and focused project modules.

**Controlling update, 2026-09-21.** The independent rescan and focused repairs
are recorded in `TASK_STATE.md` and `CURRENT_FRONTIER.md`; those current
entries supersede the historical status below. K-CERT, M1 and Target M remain
open. A conditional carrier constructor is not an actual modular inhabitant.

Principal congruence cofinality is now proved for every prime and its explicit
argument has been removed from the principal-to-all-level limit theorem.
Normalization-lift uniqueness is proved; the affine existence theorem now
derives its integrally-closed-in hypothesis for localizations and verifies
generic agreement. Global chart gluing, independent modular levels, faithful
flatness of their limit and the actual full-model producer remain unfinished.
No final source-field count or milestone is advanced by these repairs.

Bundled generic-action extension and model-independent tower types already
exist. The quotient-tower reconstruction still assumes an existing full model
and action, plus limit flatness/surjectivity. `FullPrimeToPSourceConclusion`
has no limit-realization or proved continuity clause and has not replaced the
finite-level endpoint. Comments claiming more have been corrected locally.

Focused probes and source checks pass; only needed named dependencies were
built. No whole-project build or global audit was run.

## Historical Status: Revision 5.30, 2026-09-09

The 2026-09-09 Aristotle integration adds componentwise geometric
connectedness over Va3's actual K0, the integral level-three model with
smoothness, surjectivity and generic-fibre comparison, the relative cover
normalization, and supporting SL2/CM arithmetic. See
`docs/ARISTOTLE_INTEGRATION_20260909.md` for scope and verification.

The current `modularTransferData` constructs five previously supplied cover
normalization arguments. It still takes B, the base model and its ICM proof,
baseTower, cover pro-etaleness and cover ICM. `modularHonestM1Witness` still
takes the full sourceData, tower_nonconstant and transfer_nontrivial.
Counts remain **12/14** and **0/17 eliminated from the final witness
interface**. An optional source producer supplies E, hrestrict and hp2 but
still takes fourteen fields. This is not an unconditional source package.

The component contract now distinguishes the reflex-generated E from K0.
The actual fixed level-three components are geometrically connected over K0.
The remaining E-level comparison, whole-component base-change isomorphism,
and identification with B's exact generic objects are not thereby proved.
The conditional C constructor still assumes original-base geometric
connectedness and an isomorphism of the generic comparison. Do not infer these
from the K0 result. The level-blind fixed-boundary shortcut in the archive
was excluded, so B has not been eliminated.

`StandardModularAdelicPeriodComparison` now constructs the marked classifying
map on the actual level-three Shimura double quotient, with rational-left
and principal-right invariance, and specializes it to the exact assembled
production subgroup. `StandardModularAdelicPeriodSection` proves its
surjectivity and constructs a section using actual marked period reconstruction.
`StandardModularAdelicPeriodEquivalence` now proves injectivity and the other
round trip, giving `modularPrincipalThreePeriodEquiv` for these constructed
maps. This closes the point-valued marked principal-level comparison, not
the family comparison or canonical-model gate.

The local ring normalization prerequisite is now proved in
`StandardModularFineLevelThreeRingNormalization`: a smooth marked Deuring
chart over a commutative Q-algebra satisfying the division-polynomial equation
constructs a map from the fixed coordinate ring, with the universal-curve and
both section equations. Denominator units are derived by polynomial identities,
without field or reducedness assumptions. This does not yet construct charts
for every intrinsic elliptic family or establish their descent.

The audit of `4e159af` found a specification defect in the canonical-model
special-pair and reciprocity interfaces. Remaining arithmetic repair is not
a prerequisite for the marked complex-point construction; subgroup fixedness
alone does not express a special pair. See
`docs/CANONICAL_MODEL_CONTRACT_REPAIR.md`. The exact centralizer Hodge lift and
identity/scalar exclusion are now proved. The actual standard cocharacter's
coefficient field is proved to be Q(i), with its Galois subgroup identified.
The represented rank-two complex torus splitting and positive standard CM
special-pair producer are now proved. The generic arithmetic-to-geometric
reciprocity convention adapter is also proved. `ModularCurveCMCocharacterDescent`
constructs the cocharacter on the exact rational CM torus base-changed to Q(i)
and identifies its complex pullback with the actual Hodge cocharacter on the
entire rational coordinate algebra. Specialization of the finite-level Artin
theorem and the CM Galois-action equation remain open. The
donor FLT theorem is substantive but has a 328-module Lean-4.33 closure that
is not yet ported.
`ModularCurveCMReflexNormSplitCalculation` now proves the split product
calculation of Va3 section 2.7 for the standard CM type. It evaluates the
actual descended cocharacter under both embeddings of Q(i), multiplies the
resulting matrices over arbitrary complex algebras, and identifies the
universal product with the existing CM-torus splitting on the entire rational
GL2 coordinate algebra. This retains both split coordinates; it is not the
scalar norm. `ModularCurveCMRestrictionOfScalars` now identifies
`(CMCocharacterDescent.K tensor[Q] A)^units` with the fixed represented rational
CM torus's A-points, naturally for every commutative Q-algebra A. The actual
embedded field, its quadratic basis, scalar extension, and exact matrix-unit
image are proved, not assumed. `ModularCurveCMReflexNorm` now proves that this
rational point map equals the product of the two evaluations of the actual
descended cocharacter. `existsUnique_represented_reflexNorm` proves existence
and uniqueness of the rational Hopf morphism with that formula, testing
uniqueness on the universal point after the injective extension Q -> C.
Its representative is the identity under the proved source identification.
This closes the standard Q(i) CM reflex-norm characterization, not the norm
for every special torus, Artin well-definedness, or CM Galois reciprocity.
`ModularCurveCMReflexNormQuotient` now proves that diagonal K-units map
exactly onto the existing principal rational-torus subgroup. Hence the norm
induces a proved surjective homomorphism from tensor units modulo diagonal
K-units to the existing reciprocity quotient. Its source is still explicitly
`(K tensor[Q] FiniteAdeles)^units`, not an assumed finite-idele model.
Topological finite-idelic identification and the full Artin-kernel statement
remain open; principal-element cancellation alone does not prove reciprocity.
`ModularCurveCMGaussianArithmetic` proves that the actual CM field K is the
fraction field of GaussianInt under i -> imaginary, and identifies GaussianInt
with its full ring of integers by an embedding-compatible algebra equivalence.
`ModularCurveCMGaussianCompletion` now constructs the continuous map from
each contracted rational-prime completion to the actual Gaussian-prime
completion of K. The ramification valuation formula, preservation and
reflection of integrality, and the local tensor map's diagonal formula are
proved. Complete probes and focused production source checks pass.
`ModularCurveCMGaussianWeakApproximation` proves simultaneous approximation
and density of the actual K-diagonal in the product over all Gaussian primes
above each rational prime. Its standalone proof uses ideal approximation,
Chinese remainder, and a common nonzero denominator. Probes and focused
production source checks pass. The product comparison still needs
surjectivity by closedness of the tensor image and the dimension argument;
no finite-adele equivalence or Artin theorem follows from local maps alone.
`StandardModularMarkedPeriodComparison` now proves the full three-torsion basis
of each represented period curve and constructs its point of the fixed
level-three scheme, with the curve and both ordered section equations.
`StandardModularResidualPeriodMarking` extends this to every residual
`GL₂(ZMod 3)` basis, with a proved composition law and integer-lift formula.
The integral Hodge period argument transforms by the adjugate coefficient
matrix; that scaling identity is proved. `StandardModularPeriodCovariance`
now proves curve-level compatibility and the corresponding formula for every
affine three-torsion point under one variable change. The new
`StandardModularPeriodClassifierEquivariance` consumes this proof and marked
uniqueness to identify the actual classifying algebra maps under integral
conjugation and the adjugate residual action.
`StandardModularPrincipalLevelEquality` identifies the assembled production
subgroup with the full integral principal subgroup using the level index's
coprimality. `StandardModularIntegralResidueThree` constructs the scalar
residue map on the integral completion product, proves surjectivity and
kernel `(3)`, and connects vanishing to `finiteAdeleIntegralMultiple 3`.
`StandardModularIntegralMatrixResidueThree` now constructs reduction on the
actual integral matrix and represented-point subgroups and proves that the
kernel is the exact production principal level at three. Integer matrix
lifts now prove group-level surjectivity and identify the exact integral
level-three quotient with GL2(ZMod 3), including its map on representatives.
`StandardModularPeriodFactorizationIndependence` now proves equality of the
marked classifying algebra maps from any two rational-times-integral
factorizations, including the determinant-sign and reduction compatibilities.
The map on the exact principal-level Shimura double quotient now has a
proved two-sided inverse. Scalar-preserving variable-change rigidity and
both marked sections recover the simultaneous integral transition; its
residual reduction lies in the exact principal-level kernel. The equivalence
uses the existing classifying map and section, not a cardinality argument.
This checkpoint closes no M1 production gate.
The standalone FLT and coordinate-moduli proofs are retained. Their scope is
additive point uniformization and coordinate-marked affine moduli, not yet an
intrinsic elliptic-family comparison or identification of the geometric
`[3]` kernel. Cyclotomic labels have not yet been proved geometrically connected.

## Targets

| target | state | exact meaning |
| --- | --- | --- |
| **K-IMP** | complete | Conditional Va3 transfer implementation from typed source clauses |
| **K-CERT** | open | Construction of those clauses on actual source objects |
| **M0-T** | open | Translation-complete actual Shimura/model semantics, allowing narrow external source theorems |
| **M1** | open | First nondegenerate modular `A1` invocation of `actualTargetMSpine` |

M1 is a nonvacuity milestone, not the completion of Vasiu's theorem for
`D_n^H`, `n >= 4`. No modular `Va3Lemma623SourceData` exists yet.

```text
HonestM1Witness anti-vacuity clauses: 12 / 14
Va3Lemma623SourceData fields proved at modular indices: 0 / 17
```

## Current Mathematical Reality

The repository contains checked mathematics for represented affine groups,
Hopf ideals and quotients, normalization, local/Kummer arithmetic, quotient
and equalizer descent, torsor smoothness, cotangent/Lie base change, and the
conditional Va3 transfer assembly.

The modular branch now also contains:

- an actual `GL2` Hodge morphism, literal Deligne axioms, adjoint quotient,
  reflex field, full point-set tower, CM subgroup, and standard special pair;
- actual p-adic, away-from-p, and finite-adelic levels for cover, adjoint, and
  target, with all nine compact-open proofs and level compatibilities;
- fixed integral models for `GL2`, `GL2 x G_m`, and represented `PGL2`;
- exact fixed-model coordinate identifications, direct flatness proofs, and
  actual generic-fibre equivalences for those models;
- smoothness of the exact fixed `GL2 x G_m` target model, proved from the
  Laurent-polynomial localization presentation and the represented direct
  product, and consumed by `M1Production`;
- the actual scheme-theoretic image and integral schematic closure of the
  rank-two modular symplectic embedding, with zero defining Hopf ideal and an
  explicit bialgebra equivalence to fixed `GL2/Z_(p)`;
- smoothness and connectedness of every field-valued fibre of that exact
  represented closure, proved from the principal-localization presentation of
  fixed `GL2/Z_(p)` and transported through the bialgebra equivalence;
- an explicit bialgebra equivalence from every field-valued fibre of that
  closure to standard represented `GL2` over the same field;
- the actual determinant character and represented determinant-one `SL2`
  subgroup over every fibre field, transported into the exact closure fibre;
- determinant-one factorizations of both opposite represented roots through
  that `SL2`, transported at the exact dependent indices into every closure
  fibre;
- the represented coroot `t ↦ diag(t,t⁻¹)` through that same `SL2`, with
  the Weyl/coroot identity proved on all commutative algebra-valued points and
  transported into the determinant-one subgroup of every exact closure fibre;
- both weight-`±2` coroot-conjugation identities for the represented opposite
  roots, proved on all commutative algebra-valued points and transported into
  that exact determinant-one closure-fibre subgroup;
- the opposite-root Gauss decomposition on `D(1 + uv)`, proved on actual
  represented `GL2` and `SL2` points and transported into that exact dependent
  closure-fibre determinant-one subgroup;
- arbitrary-point `U⁻ T U⁺` factorization on the unit locus of the upper-left
  matrix entry, with determinant one derived from the kernel Hopf ideal and
  the theorem transported to the exact dependent closure-fibre subgroup;
- actual object-level source-faithful split rank-one data at every exact
  represented closure fibre: transported torus and opposite roots, weight
  equations, ideal-generation, coroot, Gauss, Weyl, and algebra-valued
  conjugation identities;
- a complete represented rank-one criterion package at the exact determinant-
  one closure fibre, including closed-map surjectivity for the torus and both
  roots, all-algebra rank-one identities, injective principal-cell restriction,
  and all-algebra `U⁻ T U⁺` factorization;
- point-level equality of the represented generic embedding, transported
  through the exact base-change and fixed `GL2` point maps, with the actual
  `ModularCurveGoodLattice.symplecticEmbedding`;
- the complete split type-`A1` presentation theorem for the exact represented
  integral closure, proved from smoothness, connected fibres, and complete
  split root data after every field base change; this is deliberately not
  claimed to be an independent SGA 3 reductivity theorem;
- the actual integral cocharacter `t ↦ (t,t⁻¹)` into the represented diagonal
  torus, with character formula `(a,b) ↦ T^(a-b)`, surjective coordinate map,
  and literal composite equal to the existing integral `GL₂` coroot; these
  facts are consumed at the exact `IntLocalizedAt p hp` production indices
  and do not claim reductivity;
- the reduced Mathlib type-`A1` root datum on the actual character and
  cocharacter lattices `Fin 2 → ℤ`, with perfect dot pairing, roots and
  coroots `±(e₀-e₁)`, pairing `2`, reflection stability, and reducedness;
  its positive-coroot pairing is identified with the represented character
  evaluation and consumed at the exact production indices;
- the integral principal-open big-cell equivalence for the actual represented
  `GL₂` coordinate algebra, with forward map induced by the existing
  represented big-cell pullback and an explicit inverse on the lower, torus,
  and upper factors; both composites are proved and the exact
  `IntLocalizedAt p hp` specialization is consumed by `M1Production`;
- the exact two-principal-open cover of that integral model: its upper-left
  and lower-left universal coordinates generate the unit ideal by the
  determinant identity, so `D(a) ∪ D(c)` covers represented `GL₂`;
  `M1Production` consumes this at the exact `IntLocalizedAt p hp` indices;
- the actual root-built Weyl left translation on represented integral `GL₂`,
  proved on all four universal coordinates and on every algebra-valued point;
  it sends `a` exactly to `c`, induces the localization equivalence
  `D(a) ≃ D(c)`, and transports the checked big-cell equivalence to the
  second chart, consumed by `M1Production` at `IntLocalizedAt p hp`;
- removal of the malformed universal Va3 6.5.1.1(b) premise whose
  caller-selected closed subgroup was not the actual derived subgroup;
- the rational affine `j`-line, its Galois-equivariant complex points, and
  their classification as actual complex elliptic Weierstrass models up to
  variable change;
- explicit split torus/opposite-root generation proofs for integral and
  rational represented `PGL2`;
- an explicit fppf-surjectivity proof for the represented quotient
  `GL2 -> PGL2`, obtained from two Laurent charts and finite-cover descent;
- scheme-level fppf descent of smoothness;
- actual full-level `GL₂(ℚ) GL₂(Ẑ)` reduction: for every represented
  `g : GL₂(A_f)`, an actual rational basis-change `q` and an actual integral
  adelic factor `k` satisfy `rationalMatrixToFiniteAdeles q * k = g`;
- represented point-level form of that reduction via
  `exists_rationalGL2_mul_standardLevel`, with `k` proved to lie in the exact
  `standardModularCoverFiniteAdelicLevel.subgroup`;
- quotient-level consequence of that reduction: every actual full-level
  `ComplexShimuraPoints` class has an actual `HodgeDomain` representative at
  finite-adelic coordinate `1`, proved by
  `StandardModularFullLevelComplexReduction.fullLevel_identity_representative`;
- exact quotient-level equivalence between the represented full-level complex
  quotient and the level-restricted rational Hodge quotient, proved by
  `StandardModularFullLevelComplexReduction.fullLevelRationalHodgeEquiv` and
  consumed by `M1Production.modularFullLevelRationalHodgeEquiv`;
- the actual represented Hodge period coordinate, with nonzero lower-left
  denominator, exact eigenvector equation, and nonzero imaginary part, proved
  in `StandardModularHodgePeriod` and consumed by
  `M1Production.modularHodgePeriod`;
- the exact point-level equivalence
  `M1Production.modularHodgePeriodEquiv` between the represented Hodge domain
  and the subtype of non-real complex numbers, proved by an explicit
  represented conjugating matrix and exact matrix-entry reconstruction in
  `StandardModularPeriodCoordinate`;
- rational Möbius covariance of that period under the actual represented
  `rationalToRealGL2` conjugation action, proved in
  `StandardModularHodgePeriod.period_rational_conjugation` and consumed by
  `M1Production.modularHodgePeriod_rationalConjugation`;
- exact identification of the normalized rational Hodge relation with the
  action of actual integral matrix points, proved in
  `StandardModularRationalHodgeStabilizer.rationalHodgeRel_iff_exists_integralMatrixPoint`
  and consumed by `M1Production.modularRationalHodgeRel_iff_exists_integralMatrixPoint`;
- construction of the actual non-real `PeriodPair` and integral period lattice
  at each represented Hodge point, with the explicit denominator-scaled
  lattice equivalence under every represented integral matrix, proved in
  `StandardModularEllipticLattice.scaled_periodLattice_mem` and
  `scaled_periodLattice_mem_iff` and
  `scaled_periodLattice_preimage_eq`, and consumed by
  `M1Production.modularHodgePeriodLattice_scaled_mem` and
  `modularHodgePeriodLattice_scaled_mem_iff` and
  `modularHodgePeriodLattice_scaled_preimage_eq`;
- construction of the actual homothety quotient of represented complex period
  lattices, its setoid laws, and exact invariance of the attached modular
  period-lattice class under every represented `GL₂(ℤ)` point, proved in
  `StandardModularEllipticLatticeModuli` and consumed by `M1Production`;
- descent of that actual period-lattice class through the exact normalized
  rational Hodge quotient and transport to the represented full-level complex
  quotient, proved in `StandardModularPeriodLatticeQuotient` and consumed by
  `M1Production`;
- the actual short Weierstrass equation attached to each represented period
  pair, the exact discriminant identity
  `Δ = g₂ ^ 3 - 27 * g₃ ^ 2`, and the represented `℘`-point equation away from
  the lattice, proved in `StandardModularPeriodWeierstrass` and consumed by
  `M1Production`;
- the global rank-two lattice nonvanishing theorem
  `StandardModularLatticeDiscriminant.lattice_delta_ne_zero`, proved for every
  `PeriodPair` from the translated-`℘` differential equation, and the resulting
  actual `ComplexEllipticModel` in `StandardModularPeriodJInvariant`;
- the descended lattice `j`-invariant, its injectivity from homothety rigidity,
  and its surjectivity from the modular open/closed argument, yielding
  `periodLatticeModuliEquivComplexEllipticModuli`;
- the standalone FLT uniformization closure applied at the represented period
  pair, yielding `StandardModularPeriodUniformization.torusAddEquivCurve`, and
  the ordered-period transfer of torsion modularity, slash compatibility, and
  cusp limits to Vasiu's `(1, tau)` convention;
- the exact dependent target-unramified certificate in
  `CorrectedPreabelianTransferData`, filled internally by the modular
  constructor from the proved smooth/reductive-fibre/generic-fibre theorem;
- the based rank-two represented similitude equivalence for the actual carried
  module, basis, and perfect alternating form, consumed by
  `Va3RankTwoGoodEmbedding.genericMap`;
- the compact-open prime-to-`p` production levels at the coprime index
  `N = 3`, for cover, adjoint, and toric target, together with every required
  map and exact consumption by `ModularCurveLiteralSemantics`, `M1Production`,
  and `StandardModularCanonicalModel.principalComplexIndex`;
- direct and all-conjugates rational torsion-freeness of the production cover
  level, with the latter attached to the exact canonical-model index;
- the exact centralizer fixed-point producer,
  whose subgroup is the represented
  rational centralizer and whose Hodge point is proved fixed by every rational
  torus point using commutativity after scalar extension;
- a compiled M1 root whose `modularHonestM1Witness` fills twelve anti-vacuity
  clauses at the exact dependent objects.

The modular constructors no longer use the legacy
`IntegralModelAtP.modelReductive` field or a caller-supplied fppf theorem for
the explicit map `GL2 -> PGL2`; the canonical fppf theorem is constructed and
consumed internally.  The represented adjoint integral model is consumed
through the fixed `PGL2/Z_(p)` carrier.  The modular production signature now
also fixes the rank-two good-embedding boundary internally: its reductivity
clause is the honest geometric-fibre theorem for the actual represented
closure, and its embedding clause is the proved full `GL2 = GSp2` point map.

## Unresolved Semantics And Mathematics

- The exact represented modular closure satisfies
  `HasCompleteSplitA1Presentation`, and its integral principal-open big-cell
  equivalence, actual Weyl-translated second chart, two-open cover, and reduced
  root datum are proved.  Genuine geometric reductivity, unramified models,
  and hyperspecial named levels are now also proved for the exact `GL2`,
  represented `PGL2`, and `GL2 x G_m` objects.  The production caller cleanup
  is closed: the fixed rank-two boundary consumes these results, the exact
  Corollary 5.8.6 route is internal, and datum maps now carry typed
  real-base-change and Hodge-square compatibility instead of `HEq` tags.
  Source-faithfulness is closed on this rank-two edge: the universal section
  5.1 construction quantifies over every faithfully flat integral base and
  based free rank-two module with perfect alternating form, and the actual
  module, basis, and form feed the represented similitude equivalence used by
  the kernel/contraction proof.
- The exact target unramified theorem is now consumed by the dependent
  `CorrectedPreabelianTransferData` carrier in addition to the independent
  equality of the p-adic level with model integral points.
- `ModelGeometryBoundary.genericShimuraVariety` can return an arbitrary scheme
  unrelated by its type to the group, datum, or level.
- A fixed nonzero affine level-three scheme, a smooth universal elliptic
  Weierstrass family, its finite group-scheme level-three basis, and arbitrary
  base-change laws are now constructed.  The project-defined marked
  level-three moduli functor on affine `Q`-bases is naturally isomorphic to the
  scheme's functor of points and satisfies the proved Zariski and
  faithfully-flat descent statements.  Its identification with the exact
  principal-level Shimura moduli problem, exact complex adelic uniformization,
  canonical-model laws, and the nonconstant finite-etale tower are not yet
  proved.
- The represented period equation now has nonzero discriminant and produces
  an actual `ComplexEllipticModel`, a descended bijective lattice
  `j`-invariant, and an additive complex-torus uniformization.
- No analytic identification has yet been proved between the resulting
  level-restricted rational Hodge quotient and the actual complex points of
  the `j`-line; `fullLevelRationalHodgeEquiv` only identifies that quotient
with the represented full-level double quotient.  The period coordinate is an
exact point-level equivalence and its rational Möbius covariance is proved.
The resulting period-lattice class is descended through the exact rational
Hodge quotient and transported to the represented full-level quotient; the
lattice-to-Weierstrass comparison and the bijective `j`-invariant are also now
proved.  What remains is not discriminant or coarse `j` mathematics, but the
exact marked level-three comparison with the fixed fine-moduli scheme and its
adelic/canonical-model compatibility.
- The seventeen fields of `Va3Lemma623SourceData` have no modular producer.
  In particular, effective Galois component descent, selected-component
  faithful flatness, pro-etale EP descent, the compact-level generic map,
  Remark 3.2.15, and pro-finite integrality remain source mathematics.
- `AffineGroupHopf.IsReductive` remains a misleading public name for weighted
  root generation. The fixed-model proofs do not repair that general notion.
- `CorrectedPreabelianTransferData.actual_content` is a weak consequence
  theorem, not an anti-triviality result. `HonestM1Witness` is the production
  anti-vacuity gate.

The endpoint derives normalization, ICM transport, smoothness, and other
conclusions from the source package, but its open-immersion clause is supplied
by the unproved Va3 Remark 3.2.15 field. Status prose must describe the theorem
as conditional on that source step.

## Active Decision

Gates 3B and 3C are closed, and the production fine-level prerequisite is
installed. For every
actual faithfully flat integral base and based free rank-two module with a
perfect alternating form, the represented generic map is constructed, its
image is its kernel, and its integral schematic closure is the contraction of
that kernel. The modular generic map and integral coordinate map are both
injective, so the closure is full represented `GL2/R`, with proved flatness
and reductive geometric fibres. The former identity-map image shortcut and
aggregate certificate have been removed. The production and canonical-model
indices now use `H_p K^p(3)` with `Nat.Coprime 3 p`, compact-openness, and the
proved all-conjugates rational torsion condition.

The highest-leverage edge is contract repair within Gate 3D/3E at the exact
`principalComplexIndex` for `H_p K^p(3)`.  The fixed scheme in
`StandardModularFineLevelThreeScheme` already represents the project-defined
marked Weierstrass/full-level-three functor on affine `Q`-bases. First repair
the represented special-pair/reflex/Artin specification. Then prove that
this exact functor is the modular problem at the certified principal level and
identify its complex points with the represented adelic quotient. Then prove
algebraic Hecke equivariance, reciprocity for every relevant special pair, and
uniqueness up to unique isomorphism. The coarse `j`-line and period
additive point uniformization are checked auxiliary mathematics, but their coarse level
is not the base of the finite-etale production tower. The local Mathlib tree
has no scheme-level fine modular curve or canonical-model existence theorem,
so the remaining comparison requires an honest project proof or one narrowly
indexed trusted classical import that identifies this fixed object.

The first intrinsic Hecke prerequisite for Gate 3D is now proved.
`ModularCurveHeckeCorrespondence` descends level inclusions and finite-adelic
right translation to the actual modular double quotient and packages right
translation as an equivalence with the conjugate level.  Its fixed-level map
is proved to be the projection of the existing full-tower action.
`ModularCurveHeckeSpecialPoints` proves that these operations preserve and
reflect the represented special-point condition.  No scheme-level Hecke map,
canonical model, or reciprocity theorem is inferred from these point-level
facts.

The current tree additionally constructs the actual prime-to-`p` principal
subgroup for every index carrying `N >= 3` and `Nat.Coprime N p`, its assembled
hyperspecial level, its exact
`StandardModularCanonicalModel.principalComplexIndex`, the all-conjugates
rational torsion theorem at `N = 3`, and a level-indexed
`HeckeCompatibleModelTower` interface.  The latter still takes its models,
uniformizations, and algebraic Hecke maps as structure fields, so it is an
interface prerequisite rather than an existence or uniqueness theorem.  For
every represented special Hodge point, the tree now constructs the special
quadratic field, its represented Hopf-ideal centralizer and real torus,
identifies quadratic-field units with rational centralizer points, identifies
the real commutant and torus points with `C` and `C^×`, constructs the CM
embedding, and proves the standard `Q(i)` comparison. The counit and
comultiplication laws now package the arbitrary-special-point map as the
actual represented morphism `hodgeUniversalHom J`. These are reciprocity
prerequisites, not the scheme-level canonical model theorem.

The first full-level lattice sub-obligation is now proved: the actual
`rationalAdelicLattice g` has an extended rational basis, an actual
`q : GL₂(ℚ)`, and integral entries for the genuine adelic product `g⁻¹q`.
The focused saturation module now transports a non-unit local determinant's
residue-kernel vector through the exact completion map, proves the divided
vector integral at all finite places, and contradicts the fixed integral basis.
Consequently `rationalAdelicLatticeLeftFactorAt_det_isUnit` proves unit
determinant for the actual local factor at every represented prime.  This does
not merely prove local determinant data: the saturation module now constructs
the actual inverse entries in each exact completion and assembles the global
integral factor.

The prime-local factor is now defined through the canonical inverse of
`PadicInt.adicCompletionIntegersEquiv ℤ P`, and
`rationalAdelicLatticeLeftFactorAt_toAdic` identifies that actual local object
with the corresponding entry of `g⁻¹q` in the height-one completion.  The
field-level lemma `matrix_mulVec_div_by_of_mulVec_eq_mul` proves the exact
coordinatewise division cancellation needed after the residue relation is
transported.  The new theorems
`rationalPrimeInverse_mem_adicCompletionIntegers_of_ne` and
`integralMatrix_mulVec_div_prime_mem_at_ne` now prove the complementary
away-from-prime integrality for the divided residue vector; the distinguished-
prime transport and integral-basis contradiction now complete the
unit-determinant obstruction.  The new actual factor
`rationalAdelicLatticeIntegralFactor` satisfies both finite-adelic matrix
integrality conditions, and
`rationalAdelicLatticeLeftFactor_factorization` proves the exact global
factorization.  This closes the strong-approximation prerequisite but remains
a prerequisite interface, not a canonical-model or M1 theorem.

After Gates 3C-3F and arbitrary-boundary removal, work moves to the actual
`Va3Lemma623SourceData` producer. The K-CERT fields are theorem content and may
not be hidden behind a new wrapper or classified as generic infrastructure.

The post-M1 program must separately address the advertised `D_n^H` case. An
`A1` modular witness validates the machinery but does not settle that case.

## Evidence And Policy

- Active roadmap: `docs/VASIU_FULL_FORMALIZATION_ROADMAP.md`.
- Current dependency inventory: `CURRENT_FRONTIER.md`.
- Continuation ledger: `TASK_STATE.md`.
- Source ledger: `docs/SOURCE_LEDGER.md`.

Verification uses focused probes, source checks, and named builds. The retired
global semantic report and repository-wide administrative build are not used.
