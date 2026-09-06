# Current Frontier

**Roadmap:** Revision 5.10, mathematical checkpoint 2026-09-06.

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

**Current priority override:** work toward the actual Va3 source fields.
The actual modular reflex-prime maps are now proved to be equivalences in
`StandardModularVa3Arithmetic`. Do not infer that identity E satisfies C:
the level-three ring contains the injected quadratic Galois field constructed
in `StandardModularFineLevelThreeComponentField`. Va3 6.2.3 checks geometric
connectedness over K0; the current C asks for it over the finite Galois field.
Resolve this base distinction before selecting E or claiming trivial Q.
`StandardModularIntegralComponentBase` now constructs the rank-two integral
cyclotomic domain and proves its spectrum map finite, etale, and surjective
at p >= 5. Conjugation generates a finite faithful group with fixed ring
the base. `StandardModularIntegralComponentTorsor` now proves the canonical
tensor torsor map bijective, the quotient against arbitrary schemes, and
compatible integral/generic actions. `modularCyclotomicGaloisBase` constructs
the arithmetic datum at the exact modular reflex-prime ring. Next justify
the source-exact component comparison: C also requires a whole base component
to remain one connected component after extension. A splitting field alone
does not prove this, nor identify the fixed scheme with B's generic objects.
An unsupported specialization is not a production field closure.

The new `StandardModularFineLevelThreeComponentSplit.coordinateRingSplit`
identifies the complex scalar extension of the fixed level-three coordinate
ring with a product of two nonzero quotient rings. Concrete complex points
prove both factors nonzero. `StandardModularFineLevelThreeComponentCurve`
now identifies the first quotient with a localization of C[X] at a nonzero
polynomial and proves it is a domain. `StandardModularFineLevelThreeComponentConjugate`
now exchanges the actual quotient rings by complex conjugation, proves the
second factor is a domain, and proves both prime spectra connected.
`StandardModularFineLevelThreeComponentBaseChange` now proves the first
quotient remains a domain after every field extension of C. Next handle the
second factor's conjugate scalar structure and scheme-level geometric
connectedness, then address the selected component's identification with the
production generic scheme required by `Va3GenericComponentComparison`.
Do not resume the CM tensor-surjectivity branch as the default next task.
No source field is counted merely for this splitting.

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
- the classical rank-two lattice theorem
  `StandardModularLatticeDiscriminant.lattice_delta_ne_zero`, proved from the
  translated-`℘` differential equation and valid for every `PeriodPair`; it
  closes the nonvanishing of `g₂ ^ 3 - 27 * g₃ ^ 2` and constructs the actual
  `ComplexEllipticModel` in `StandardModularPeriodJInvariant`;
- descent of that elliptic model and its `j`-invariant to period lattices up to
  homothety, injectivity from lattice rigidity, and surjectivity by the
  open/closed modular-function argument in `LatticeJSurjectivity`; in
  particular `periodLatticeModuliEquivComplexEllipticModuli` is an actual
  equivalence;
- the copied FLT uniformization theorem is applied at the represented period
  pair in `StandardModularPeriodUniformization`, producing the additive
  equivalence `torusAddEquivCurve` from the exact complex torus to the actual
  affine elliptic curve; `StandardModularTauTorsionModularForm` also proves the
  ordered-period lattice comparison and transports the torsion modular-form,
  slash-action, and cusp-limit theorem to Vasiu's `(1, tau)` convention;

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
- the centralizer fixed-point producer at the exact canonical-model index:
  the modular construction uses the actual rational
  centralizer inclusion, proves universal point-map injectivity, and proves
  torus-fixedness of the Hodge point from commutativity after real scalar
  extension; the separate `ModularCurveSpecialPointHodgeFactorization` now
  proves the exact Hopf-map factorization. Identity/scalar-image
  factorizations are ruled out by `ModularCurveHodgeNonScalar`. The standard
  CM subgroup now has an explicit rank-two complex bialgebra splitting, and
  these proofs are combined in the positive
  `standardCMRepresentedSpecialPair` producer;
- the standard actual Hodge cocharacter's Laurent coefficient field: it is
  exactly Q(i), finite over Q and not Q, with the proved actual stabilizer and
  explicit `Aut(C/Q(i))` identification in `ModularCurveCMSpecialReflexField`;
- the fixed nonzero affine level-three scheme
  `StandardModularFineLevelThreeScheme.scheme`, its universal elliptic
  Weierstrass family, a split torsion algebra with transported Hopf structure,
  an isomorphism from the constant level group to that Hopf group, and stable
  base-change laws; the project-defined marked level-three moduli functor on
  commutative `Q`-algebras is naturally isomorphic to this scheme's functor of
  points by `moduliFunctorNatIso`, with Zariski and faithfully-flat descent.

## Highest-Leverage Edge

The audit of `4e159af` changes the immediate order: first repair the
special-pair/reciprocity specification. The old fixed-point definition admits
the identity subgroup at every Hodge point; its all-pairs law forces trivial
Galois action. This was an impossible intended contract, not a Lean
inconsistency. No reciprocal-law caller input has been discharged.
See `docs/CANONICAL_MODEL_CONTRACT_REPAIR.md`. The Hodge lift is proved and the
standard cocharacter coefficient field is computed; do not redo these edges.
The standard represented-pair repair is complete. The generic
arithmetic-to-geometric reciprocity convention adapter is proved. The actual
cocharacter now descends to the exact rational CM torus over Q(i), with equality
of the complete complex rational-coordinate pullback proved in
`CMCocharacterDescent.descendedCocharacter_complex` in the focused module
`ModularCurveCMCocharacterDescent`. The revised immediate edge is the ordered
three-torsion marking on the period curve, followed by its actual coordinate-ring
classifying map and exact principal-level adelic comparison. The first two
are now proved in `StandardModularMarkedPeriodComparison`:
`periodThreeTorsionEquiv` and `markedPeriodClassifyingMap_spec`. The latter
identifies the curve and both specified ordered points under one variable
change. `StandardModularResidualPeriodMarking` now extends the classifying
map to every `GL₂(ZMod 3)` marking, proves the matrix composition and integral
lift formulas, and identifies the actual integral Hodge transformation of
one-third-period arguments by the adjugate matrix.
`exists_integralPeriodVariableChange` in the focused module
`StandardModularPeriodCovariance` now proves the curve-level
covariance and carries every affine three-torsion point by that same variable
change. `residualPeriodClassifyingMap_integral` in
`StandardModularPeriodClassifierEquivariance` now proves equality of the actual
classifying algebra maps under the adjugate residual action.
`StandardModularPrincipalLevelEquality` now proves that the exact assembled
subgroup equals the full integral principal subgroup at every coprime
production level. `StandardModularIntegralResidueThree` proves surjective
scalar reduction on the existing integral completion product, with kernel
`(3)` and the exact `finiteAdeleIntegralMultiple 3` characterization.
`StandardModularIntegralMatrixResidueThree` now constructs reduction on the
actual integral matrix and represented-point subgroups and identifies the
kernel with the exact production level-three subgroup at every p ≥ 5.
Integer matrix lifts now prove group-level surjectivity, and
`integralPointLevelThreeQuotientEquiv` identifies the exact integral
production-level quotient with GL2(ZMod 3), with its representative formula.
`StandardModularPeriodFactorizationIndependence` now proves independence of
the actual marked classifying algebra map from rational-times-integral
factorization, using integer transition matrices, reduction compatibility,
and the central involution for determinant -1.
`StandardModularAdelicPeriodComparison` constructs the adelic marked map,
proves rational-left and principal-right invariance, and descends it through
the existing Shimura double quotient. `modularPrincipalThreePeriodClassifyingMap`
specializes it to the exact production subgroup for p >= 5.
`StandardModularPeriodMarkingRecovery` recovers a residual matrix from any
independent ordered pair of period three-torsion points and proves transport
of exact order three under variable change. `StandardModularMarkedPeriodSurjectivity`
uses the actual universal fibre, period-model existence, and marked uniqueness
to prove surjectivity of the residual marked classifier.
`StandardModularAdelicPeriodSection` now proves surjectivity at the exact
production subgroup and constructs `modularPrincipalThreePeriodSection` with
its right-inverse law. `StandardModularPeriodVariableChangeRigidity` retains
the actual scalar and torsion-point formula while recovering the integral
matrix. `StandardModularResidualMarkedRigidity` uses both marked sections
to prove the simultaneous Hodge/residual transition, including determinant -1.
`StandardModularAdelicPeriodEquivalence` uses the exact reduction kernel to
prove injectivity and the remaining round trip. Thus
`modularPrincipalThreePeriodEquiv p hp hp5` is the constructed point-valued
equivalence at the production subgroup, not an arbitrary set equivalence.
The remaining geometric/family and level compatibilities must be proved for
these fixed maps; intrinsic family representability is not supplied by this
point-valued theorem.
`StandardModularFineLevelThreeRingNormalization` now proves normalization
over arbitrary commutative Q-algebras of a Deuring chart satisfying the curve
and three-division-polynomial equations, with unit `a3`, smoothness factor,
and abscissa. It derives both normalization denominator units and the tangent
denominator unit; these are not supplied as extra fields. Its coordinate-ring
map identifies the actual universal curve and both sections under one
variable change. Intrinsic elliptic families still require local chart
existence, the intrinsic torsion-to-polynomial implication, and gluing.
Artin specialization and the actual CM Galois-action equation remain separate
later obligations, not prerequisites for that bridge.
The user-directed source-mathematics pass has now proved the standard CM
cocharacter product from Va3 section 2.7 in
`ModularCurveCMReflexNormSplitCalculation`. Both factors are evaluated from
the descended cocharacter; their universal product equals the existing
represented split CM-torus inclusion on the whole rational coordinate
algebra. `ModularCurveCMRestrictionOfScalars` now proves the actual
`Res_(Q(i)/Q) Gm` functor identification with the fixed rational CM torus:
`restrictionOfScalarsPointsEquiv` is a group equivalence for every commutative
Q-algebra, with proved naturality and explicit matrix entries. It uses the
actual embedded cocharacter field and no supplied representation theorem.
`ModularCurveCMReflexNorm` now proves the two embedding evaluations and their
cocharacter-product equality for every tensor unit over every complex algebra.
`existsUnique_represented_reflexNorm` proves uniqueness of the rational Hopf
morphism with this formula by injective scalar extension of the universal
point. Thus the standard-CM represented reflex norm is characterized, with
identity representative under the proved restriction-of-scalars identification.
`ModularCurveCMReflexNormQuotient` now proves the exact image of diagonal
K-units is the principal rational-torus subgroup. The norm kills them in
the existing reciprocity quotient and descends to a surjective homomorphism
from the tensor-unit group modulo those diagonal units. Next identify this
tensor source with the actual finite ideles, with topology and diagonal-map
compatibility, before proving the full Artin-kernel assertion.
`ModularCurveCMGaussianArithmetic` now proves `IsFractionRing GaussianInt K`
at the actual embedding i -> imaginary, and proves GaussianInt is the full
integral closure of Z in K, with an embedding-compatible equivalence to O_K.
`ModularCurveCMGaussianCompletion` constructs each contracted rational prime
and the continuous completion embedding, proves the ramification valuation
formula and preservation/reflection of integrality, and constructs the local
tensor map with its exact diagonal formula. The standalone supporting proof
is `External/FLT/AdicCompletionEmbedding`.
Next prove the local decomposition K tensor[Q] Q_p into the product of the
completions at Gaussian primes above p. Density is now proved by
`ModularCurveCMGaussianWeakApproximation.diagonal_dense_above`, at Mathlib's
actual finite primes-over index. `External/FLT/AdicWeakApproximation` proves
integral approximation, Chinese-remainder simultaneous approximation, and
common-denominator reduction for arbitrary completed targets.
Next assemble the local maps on that exact index and prove surjectivity by
finite-dimensional closedness of the image, which contains the now-proved
dense K-diagonal. Then prove injectivity by the local dimension sum.
No
finite-idelic identification or CM Galois-action theorem is claimed yet.
Before a standalone Artin port, identify the finite extension and its abelianity,
and the theorem relating it to the modular-point field. The donor endpoint
does not construct those inputs or prove the CM equation.

Gates 3B and 3C and the fine-level migration are closed. The production
boundary consumes the actual generic comorphism, its kernel, and contraction
for every faithfully flat integral base and actual based free rank-two module
with perfect alternating form. The former identity-map image and aggregate
certificate have been removed.

The controlling edge is Gate 3D/3E at the fixed index
`StandardModularCanonicalModel.principalComplexIndex p hp
  (ModularPrincipalLevelIndex.three p hp five_le_p)`.  The fixed affine scheme
now represents the project-defined marked Weierstrass/full-level-three functor
on affine `Q`-bases, so the next theorem must identify that exact functor and
its complex points with the represented principal-level adelic quotient. Then
prove algebraic Hecke equivariance across principal levels, reciprocity for
every relevant special pair, and uniqueness up to unique isomorphism. This
must make the modular generic scheme independent of
`ModelGeometryBoundary.genericShimuraVariety`.

The special-point prerequisites have advanced: the represented Hodge morphism
is now a Hopf morphism, the rational and real centralizer tori are identified
with the associated quadratic field and `C^×`, the CM embedding is
constructed, the standard `Q(i)` comparison is proved, and every arbitrary
special Hodge point gives an indexed centralizer fixed-point witness.
The missing represented factorization cannot be replaced by fixedness.
These are prerequisites for a corrected all-special-pair reciprocity statement;
the reciprocity law and scheme-level canonical model are still open.

The local dependency scan found no Mathlib scheme-level modular-curve or
canonical-model existence theorem.  Project code now proves the affine
functor-of-points characterization, but not its equality with the exact Shimura
moduli problem or its adelic complex uniformization.  The next implementation
must prove that comparison or consume one narrowly indexed trusted classical
theorem identifying this fixed object. It must not turn the conclusion into a
caller field or compare a newly named object with the still-arbitrary boundary
choice.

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
 Hodge quotient and transported to the full-level quotient.  The classical
 comparison with complex elliptic Weierstrass moduli and the descended
 `j`-coordinate are now proved by `StandardModularPeriodJInvariant`,
 `StandardModularLatticeJRigidity`, and `LatticeJSurjectivity`.  The remaining
 boundary is the exact comparison of the represented quotient, including its
 finite-level marking, with the fixed fine-level scheme and its canonical laws.

The represented short Weierstrass equation has now crossed the former analytic
boundary.  `StandardModularLatticeDiscriminant.lattice_delta_ne_zero` proves
its discriminant nonzero for every rank-two period pair by a translated-`℘`
ODE argument, and `periodPair_model_isElliptic` supplies the exact ellipticity
witness.  `StandardModularPeriodUniformization.torusAddEquivCurve` then gives
the actual additive complex-torus uniformization.  This closes the coarse
lattice/elliptic-curve comparison; it does not by itself identify the marked
level-three family with the exact adelic Shimura quotient.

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
actual conjugate for every non-real `τ`.  Together with the proved
discriminant and lattice-rigidity chain, this identifies period-lattice classes
with complex elliptic Weierstrass moduli.  It still does not supply the exact
marked principal-level adelic quotient comparison.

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

1. repair the represented special-pair and reflex/Artin contract, then
   construct the actual cover canonical model at the fixed coprime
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
Hodge lift through the exact real centralizer and the represented complex
torus splitting are now proved and packaged as the standard CM represented
pair. Cocharacter descent to Q(i) is now proved. The immediate missing theorem
is the represented norm, followed by the minimized FLT finite-level Artin port with an
explicit arithmetic-to-geometric Frobenius inversion. Only then resume the
fine modular comparison. The former `Q(i)` supplied-map carrier has been
deleted and cannot be reintroduced as a substitute for these constructions.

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
