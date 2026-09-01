# Project Status

**Authoritative status, Revision 5.6, 2026-09-01.** Older reports are
historical where they conflict with this file.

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
- the exact ellipticity boundary for that represented equation:
  `M1Production` proves that its `WeierstrassCurve.IsElliptic` predicate is
  equivalent to nonvanishing of the displayed lattice discriminant; the
  classical nonvanishing theorem itself remains open.  The local analytic
  obstruction to an off-lattice repeated cubic root is proved, and all three
  represented half-period values are proved simple at the exact period pair;
  the exact algebraic consequence of a vanishing discriminant is also proved:
  any two of those simple branch values coincide, consumed by
  `M1Production.modularPeriodPair_halfPeriod_values_eq_of_delta_eq_zero`;
- the exact contrapositive interface from first/second half-period branch
  separation to discriminant nonvanishing, proved in
  `StandardModularPeriodWeierstrass` and consumed at the represented modular
  indices by `M1Production`;
- the three represented nonzero half-period points are proved pairwise
  distinct modulo the actual period lattice, consumed at the exact indices by
  `M1Production.modularPeriodPair_halfPeriod_points_pairwise_distinct_mod_lattice`;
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
  Source-faithfulness is not yet closed: its section 5.1 universal closure
  field is still proved only for base changes of the fixed standard lattice,
  rather than every faithfully flat integral base and free rank-two enveloping
  lattice.
- The exact target unramified theorem is proved, but the dependent
  `CorrectedPreabelianTransferData` carrier stores only equality of the target
  p-adic level with model integral points.  It still needs the unramified-model
  half at the stored dependent target.
- `ModelGeometryBoundary.genericShimuraVariety` can return an arbitrary scheme
  unrelated by its type to the group, datum, or level.
- No actual scheme-level modular canonical model or nonconstant finite-etale
  tower is constructed.
- The represented period equation is not yet known to have nonzero
  discriminant.  Therefore it has not yet produced an actual
  `ComplexEllipticModel` or a descended `j` map.
- No analytic identification has yet been proved between the resulting
  level-restricted rational Hodge quotient and the actual complex points of
  the `j`-line; `fullLevelRationalHodgeEquiv` only identifies that quotient
with the represented full-level double quotient.  The new period coordinate
is now an exact point-level equivalence; its rational Möbius covariance is now
proved, but the
resulting `j`-invariant has not yet been descended through the quotient.  The
exact normalized relation is now reduced to the represented `GL₂(ℤ)` action.
An actual `PeriodPair` and integral lattice, together with the
denominator-scaled change-of-lattice equivalence and its homothety class, are
proved; the comparison of that lattice quotient with algebraic Weierstrass
 moduli and the descended `j`-invariant remain unproved.  The represented
 short Weierstrass equation and its exact discriminant formula are now also
 proved, but nonvanishing of that discriminant remains open.  The period-lattice
class itself is now descended through the exact rational Hodge quotient and
transported to the represented full-level quotient.  If the discriminant
vanishes, the exact represented first half-period branch value is now proved
to equal the second and third; the missing theorem is the converse branch-value
separation.  The underlying three nonzero two-torsion classes are now proved
pairwise distinct modulo the exact represented lattice, but the missing global
fiber/degree theorem is still required to separate their `℘`-values.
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

Gate 3C's universal section 5.1 calculation is now source-faithful. For every
actual faithfully flat integral base and based free rank-two module with a
perfect alternating form, the represented generic map is constructed, its
image is its kernel, and its integral schematic closure is the contraction of
that kernel. The modular generic map and integral coordinate map are both
injective, so the closure is full represented `GL2/R`, with proved flatness
and reductive geometric fibres. The former identity-map image shortcut and
aggregate certificate have been removed.

The highest-leverage edge is now Gate 3D/3E at the exact neat principal-level
index: construct the algebraic modular canonical model, its complex
uniformization, algebraic Hecke equivariance, reciprocity for every relevant
special pair, and uniqueness up to unique isomorphism. The full-level `j`-line
and period/Weierstrass development remain useful auxiliary mathematics, but
their coarse level is not the base of the finite-etale production tower. A
smaller Gate 3B repair still must carry the already proved exact target
unramified theorem through the dependent transfer data rather than reducing
hyperspeciality to integral-point equality alone.

The first intrinsic Hecke prerequisite for Gate 3D is now proved.
`ModularCurveHeckeCorrespondence` descends level inclusions and finite-adelic
right translation to the actual modular double quotient and packages right
translation as an equivalence with the conjugate level.  Its fixed-level map
is proved to be the projection of the existing full-tower action.
`ModularCurveHeckeSpecialPoints` proves that these operations preserve and
reflect the represented special-point condition.  No scheme-level Hecke map,
canonical model, or reciprocity theorem is inferred from these point-level
facts.

The current tree additionally constructs the actual principal congruence
subgroup for every `N >= 3`, its exact
`StandardModularCanonicalModel.principalComplexIndex`, and a level-indexed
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
