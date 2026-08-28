> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Moonen-objection ledger — iteration 10 update

Status changes this iteration:
- **The sectioned quadratic step is no longer a `Prop` interface.** The previous
  `SectionedQuadraticNormalizationData` (finite normal + section only) was an
  overstatement — it did not describe a quadratic normalization. It is demoted to
  `Open.SectionedFiniteNormalizationSkeleton`. The genuine data
  `ActualSectionedQuadraticNormalizationData` now carries the *actual* generic
  quadratic extension `Frac(E) = Frac(R)(√z)`, and the section contradiction is
  **derived** (`section_rules_out_vertical_squareclass`) from the section
  `E → V` — no element `b ∈ V` is supplied by hand.
- **The former `...Etale : Prop := Algebra.Etale R E` non-interface** is removed
  from the verified file; the étale conclusion is now an explicit *Open*
  conjecture (`sectioned_quadratic_normalization_isEtale_conjecture`).
- **Invariant-ring identification corrected**: `FiniteGroupQuotientData` records
  `algebraMap_injective`, so `A ≃ B^G` (`fixedRingEquiv`) is honest.

---

# Moonen-objection ledger — iteration 9 update

Status change this iteration:
- **Prime-fibre transitivity is no longer an assumption.** The former
  `primes_transitive` field of `FiniteGaloisAlgebraData` is replaced by the
  theorem `primes_transitive_of_fixedRing`, derived from the genuine invariant-ring
  hypotheses (`Algebra.IsInvariant A B G`, `Finite G`) via Mathlib's
  `Algebra.IsInvariant.exists_smul_of_under_eq`. `FiniteGaloisAlgebraData` is thus
  a real finite `A`-linear Galois cover with `A = B^G`, not a surrogate carrying an
  assumed transitivity.

Still NOT resolved (honest):
- The full `GST` finite-level theorem remains conditional on purity and density.
- `SectionedQuadraticNormalizationEtale` (Va2 6.8.1 conclusion) is an interface:
  Stage A (square-class normal form) and Stage B (section contradiction) are
  proved, but the full deduction and Stage C (power-series `R = V[[x]]`) are not.
- The principal preabelian existence theorem stays conditional.

No row is claimed both **proved** and **used in the principal theorem**.

---

# Moonen-objection ledger

Per Section 15 of the iteration protocol.  Moonen's criticism is considered
formally resolved only when every row is **proved** and **used in the principal
theorem**.  The principal existence theorem for preabelian type is currently
`Conditional` (`Main.preabelian_conditional`); consequently every row below is
either a verified *local slice* or remains `Conditional`/`Open`.  Rows marked **C** are conditionally proved relative to the named exact interfaces; **O** denotes a remaining supplier theorem.  Earlier open classifications are superseded by this table.

Legend: **V** = a genuine Lean theorem is proved (local/restricted form);
**C** = stated as an explicit named hypothesis in `Conditional`;
**O** = precise statement only, in `Open`; **—** = not yet represented.

| Issue | Required Lean theorem | Status | Where |
|-------|-----------------------|--------|-------|
| Integral tensor families | Tensor stabilizer is reductive | O | `Open.OpenProblems` (tensor reductivity, §4.3.10) |
| Derived plus centre | Full closure `(G^der · Z^0)/C` is reductive | C | `Tensors.lean` assembly; placeholder chain still conditional |
| Hodge-type deformation | Completed local ring is formally smooth | C | `Bridge.lean` (crystalline-deformation output as named input) |
| Divided-power bridge | `V_0`-point extends through normalization | O | not yet represented (recorded in `MATHLIB_GAPS.md`) |
| Good Hodge covers | Concrete cover for the formalized finite-product classical package | C | `MoonenGoodHodgeCoverClassicalAdjointCore.goodHodgeCover_classicalAdjoint`; first-principles instantiation of standard interfaces remains in `Open.OpenProblems` |
| Central quotient | Action is free and quotient is an ICM | C | `Descent.lean` (`AffineDescent.fixedSubring_isIntegral` proves the affine integrality core only) |
| Component lifting | Required lifted points exist densely | O/C | `LEDGER.md` items 2–4; `Conditional.ComponentLifting`; `Open` for noncompact `D_l^ℍ` |
| Going-up | Normalized cover is pro-étale | V (local + finite-level elimination) / C (global) | `Verified.local_kummer_going_up`, `Verified.dvr_etale_of_finite_torsionFree_formallyUnramified`, `Verified.etaleAt_of_dense_etaleLocus`, `Verified.etale_everywhere_of_dense_kummer_lifts` (local + finite level); `Conditional.tame_going_up_of_density_purity_and_descent` (global) |
| `D_l^ℍ` residual passage | `GST` §8.2.4 target passage | C | General classical-cover-to-target assembly is proved in `Conditional.PreabelianCorrectedPassage`; density, purity, and the four exact GST target interfaces remain source boundaries.  The historical noncompact component-lifting target remains separately open. |

## Sub-entry: local Kummer obstruction vs. density–purity globalization

Unpacking the three unresolved rows above (component lifting, going-up, `D_l^ℍ`
completion), the going-up mechanism of `GST` Cor. 8.2.3 splits into two parts with
**different** status this iteration:

| Part | Statement | Status |
|------|-----------|--------|
| Local Kummer ramification obstruction | `[Va3, Lem. 6.8.1]` / §6.8.1: `b^ℓ=u·π^a`, tame, `0≤a<ℓ` ⇒ `a=0` ⇒ residual cover finite étale | **V** — `Verified.local_kummer_going_up` |
| Finite-level density–branch-locus **elimination** | dense étale locus + structured purity ⇒ branch locus empty ⇒ finite étale | **V** (density fully proved) / **C** (purity structured) — `Verified.etaleAt_of_dense_etaleLocus` |
| Density **supplier** (Prop. 8.2.2) | image of Witt/canonical lifts is Zariski dense | **O** — `Open.ordinaryLifts_dense_8_2_2` |
| General Zariski–Nagata purity | `[Gr2, X.3.4(i)]` over the regular `V`-scheme | **O**/gap — `MATHLIB_GAPS.md` |
| Pro-étale inverse-limit globalization + smoothness/EP descent | passage to the tower | **C**/**O** |

**Honest reading.**  The *local Kummer obstruction is verified*, and this
iteration additionally verifies the *finite-level density–branch-locus
elimination* (density proved, purity as a structured input).  The
**density–purity globalization** — supplying the density (Prop. 8.2.2 from
generalized Serre–Tate theory), proving general Zariski–Nagata purity, and
passing to the pro-étale inverse limit — is **not** verified.  No Moonen row is
therefore claimed resolved.

## Notes

* **Going-up row** now has, beyond the verified local Kummer core, a verified
  finite-level density–branch-locus elimination theorem
  (`Verified.etaleAt_of_dense_etaleLocus`) in which the density argument is fully
  formalized and purity is a structured input.  The *global* density supplier,
  the general purity theorem, and pro-étaleness of the tower remain named inputs.
* The verified local slices are genuine Lean theorems over concrete rings with
  `#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`; they
  are **not** substitutes for the corresponding global objections, which stay
  `Conditional`/`Open`.

## 2026-07-15 conditional-local update

No Moonen theorem is used to manufacture the completed base. The local algebra is now parametrized by arbitrary `GSTCompletedLocalBaseData`; constructing that data from geometric input is explicitly a later adapter task.

## 2026-07 local-étaleness correction

`Verified.EtaleAtPrime` now means Mathlib's scheme-theoretic `Algebra.IsEtaleAt`.
The former stronger `Algebra.Etale A_p B_q` condition is retained only as
`StrongEtaleLocalRingMap`; it is not used to define the branch locus. See
`ETALE_AT_PRIME_REFACTOR_REPORT.md` and `LOCAL_ETALE_NOTION_AUDIT.md`.

## Localized product/fixed-ring audit (2026-07-21)

The selected-factor route now uses the actual finite-product decomposition and actual section-selected coordinate. Historical whole-algebra transport wrappers are isolated under a historical namespace. The tame invariant route is stopped honestly at the absent injective fixed-ring identification; no tower-wide conclusion is packaged as input.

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

## Va3 §6.8 / GST §8.2 source-closure correction (2026-07-30)

The corrected preabelian paper (arXiv:math/0307098v1, §6.8) leaves the final noncompact residual cases to later work. The supplier is not merely announced or absent: *Generalized Serre–Tate Ordinary Theory* (arXiv:math/0208216v4), Proposition 8.2.2 proves the required canonical-lift/Witt-reduction density, Corollary 8.2.3 derives the pro-étale integral model under its center and prime assumptions, and §8.2.4 applies this to complete the residual `D_n^H`, `n ≥ 4`, cases in characteristic at least five. The announced toroidal paper is unnecessary for this criterion-(b) route, though compactification gives the separate criterion-(a) route.

Current formal status:

* Va3 §6.8.1 local ramification mechanism: verified in substantial detail.
* GST Proposition 8.2.2 density supplier: now represented by `GSTCanonicalLiftDensityData`, `gst82_ordinary_subset_wittReductions`, and `GSTCanonicalLiftReductionsDense.of_GST82`; its deep source premises remain named inputs.
* GST Corollary 8.2.3: represented by a separate pro-system assembly `gst_corollary_8_2_3`, not conflated with one finite étale level.
* GST §8.2.4: represented by `gst_section_8_2_4_residual_DnH` with the exact rank and characteristic bounds.

Still external are the CM theorem for canonical lifts, torus reciprocity/class-field-theory lifting, Zariski–Nagata purity, global Shimura component and quotient facts, and extension-property descent. See `PREABELIAN_VA3_GST_SOURCE_CLOSURE_AUDIT.md` for the sentence ledger.

---

## Moonen-facing phase: Prompt 1 root-string update

The top-level tensor issue remains **open**: forward invariance of the
projector, Killing, and inverse-Killing tensors does not prove Vasiu Proposition
4.3.10(b).  This round verifies only one dependency inside that issue.

The generic-to-integral root-vector chain is now formalized. An explicit finite
characteristic-zero decomposition into invariant irreducible root-`sl₂`
summands, together with their dimension bounds, yields global generic
nilpotence relative to the precise one-summand classification theorem missing
from Mathlib. Faithful extension descent and torsion-free fraction-field
descent then prove integral `X ^ p = 0`, and the existing exponential API
applies. Callers no longer supply a filtration or nilpotence. Constructing the
integral Chevalley root vector and concrete generic decomposition from the
group scheme, and promoting the additive family to a root subgroup scheme,
remain open. Reverse stabilizer recovery, torus/semisimple-group recovery,
smooth reductivity, and schematic-closure equality also remain open. See
`ROOT_SL2_NILPOTENCE_SOURCE_AUDIT.md`.

## Root-vector scalar-extension naturality (2026-07-31)

`Verified/TruncatedExponentialBaseChange.lean` proves that factorial-unit
coefficients and the full truncated-exponential polynomial commute with scalar
extension. `Conditional/RootOneParameterBaseChange.lean` extends the
root-vector nilpotence package to `TensorProduct R A M` for every commutative
`R`-algebra and proves compatibility of the parameterized family on base-ring
parameters, together with additive and inverse laws for all `A`-parameters.
This supplies the scalar-extension-natural family required before a
functor-of-points construction. Representability by `G_a`, closed immersion,
Chevalley root-subgroup identification, and the remaining group recovery are
not claimed.

## Derived-centre round (Vasiu Lemma 3.1.6)

The independent entry point `RequestProject.MoonenDerivedCentreCore` now
exports the verified finite-character-cokernel theorem and a proof of Vasiu
Lemma 3.1.6 relative to sharply named standard group-scheme interfaces.  See
`DERIVED_CENTRE_REDUCTIVITY_SOURCE_AUDIT.md`.  Moonen Problem 5.9.4 is reduced
to those interfaces, not claimed fully internally formalized.  This does not
change the status of Proposition 4.3.10(b) or Moonen Claim 5.9.2.

## Root one-parameter subgroup round

`RequestProject.MoonenRootSubgroupCore` now verifies the algebraic kernel of the truncated-exponential sentence in Proposition `prop:lie-recovery`, §3.2: root-`sl₂` nilpotence, matrix additive family, arbitrary-algebra naturality, primitive-coordinate recovery, pointwise injectivity, and surjectivity of the explicit polynomial coordinate-ring pullback. The final affine/open translation is isolated as `MatrixOpenFactorizationInterface`, indexed by that actual pullback and its surjectivity. Construction of primitive Chevalley coordinates and identification with the Chevalley root subgroup remain open. Proposition 4.3.10(b) and Moonen Claim 5.9.2 are not resolved.

## Separated-spectrum and corrected AE.3 boundaries (2026-08-01)

`RequestProject.MoonenTorusWeightCore` exports the proved unit-separated
finite-spectrum kernel: integral Lagrange projectors are orthogonal and
idempotent, sum to the identity, give a direct-sum decomposition, and carry the
prescribed scalar action.  Source-specific construction of the actual integral
Cartan operator, bounded root-`sl₂` weights, and its split annihilating
polynomial remains external.

The root-matrix boundary now follows the corrected architecture in Vasiu,
*Points of the Integral Canonical Models...*, Addenda and Errata §AE.3.  Its
affine and determinant-open interfaces are indexed by the actual natural
family and explicit polynomial pullback; the compatibility, pullback
surjectivity, and universal determinant invertibility are concrete theorems.
This does not identify the family with a Chevalley root subgroup.

## AE.3 elementary `p`-Lie-recoverable torus reconstruction (2026-08-01)

The public cone `RequestProject.MoonenPLieRecoverableTorusCore` now verifies the
source-specific elementary chain: nondivisible occurring integer characters
produce a unit-separated integral Lie spectrum; generic character eigenspaces
produce the split annihilating polynomial; injective scalar extension descends
it to the lattice; and integral projectors recover both the decomposition and
the occurring characters.  No integral decomposition, projectors, pairwise-unit
condition, or annihilating relation is stored in the source-facing data.

The finite family of generating subtori, its common refinement, and equality of
represented split tori are not claimed complete.  Construction of Vasiu's
actual standard subtori and the range `s ≤ p ≤ 2s` remain open, as do root
subgroup identification and SGA 3 generation.

## AE.3 finite `p`-Lie-recoverable family completion (2026-08-01)

The public cone now verifies the finite-family common integral refinement and recovery of every full occurring character.  Represented-torus equality is relative only to the exact standard reconstruction statement that equal faithful character actions on the actual recovered decomposition give equal represented tori.  Construction of Vasiu's concrete subtori, the numerical bounds, the mixed range, root identification, and SGA 3 generation remain open.

### AE.3 split-torus endpoint repair
The final represented-torus interface now uses the canonical recovered common
integral decomposition and the actual action character on every joint spectral
summand.  Character equality is derived generatorwise from Lie differentials;
faithful represented-torus equality remains relative only to the standard
split-torus reconstruction theorem.  No construction of Vasiu's actual
standard subtori or numerical-bound verification is claimed.

### Bounded root-family polynomial infrastructure
Verified: degree-`<p` matrix coefficient families, universal one-variable and
bivariate polynomial matrices, the universal polynomial group-law predicate,
and arbitrary ring-map compatibility of evaluation.  Open: the exact
`MvPolynomial.coeff` extraction lemma, hence also coefficient recursion and
bounded-degree uniqueness.  No Chevalley root-family identification is claimed.

### Represented Lie-action semantic repair (2026-08-02)
The final interface is now `RepresentedSplitTorusLieAction`: each represented torus has actual generator endomorphisms, and its action character is tied to those operators by their action on the common generic basis.  Theorems `actionCharacter_eq_of_lieAction_eq_H` and `recoveredActionCharacter_eq_of_lieAction_eq` recover character functions from equality of these actual operators; `pLieRecoverable_tori_equal_of_lie_equal` then gives equality of faithful represented split tori relative only to the standard faithful-character reconstruction field.  The recovered joint decomposition is unchanged.  Construction of Vasiu's standard subtori, numerical bounds, the range `s ≤ p ≤ 2s`, root-subgroup reconstruction, and SGA 3 assembly remain open.

## Bounded additive-family uniqueness update
The universal degree-`<p` additive matrix-family cone now proves exact coefficient convolution, above-bound product vanishing, coefficient recursion, derived differential `p`-nilpotence, identification with `rootMatrixExp`, scalar-extension compatibility, and uniqueness.  Supplying Vasiu's actual represented Chevalley families and SGA 3 generation remains open.

## Full extension-algebra bounded-family identification (2026-08-02)
`BoundedMatrixPolynomialFamily.evalOver` accepts arbitrary extension-algebra
parameters and is natural under algebra homomorphisms.  Coefficientwise scalar
extension preserves the genuine universal additive identity, identity, and
differential.  The bounded family therefore determines the canonical
`rootMatrixOneParameter_natural` over every commutative extension algebra.
Actual represented Chevalley polynomial-family construction remains the next
source-facing boundary.

## Actual polynomial representation adapter (2026-08-02)
The verified cone no longer asks callers to supply a bounded family or a
universal polynomial group law.  It derives both from an actual natural
additive `GL_n` family represented by coordinate polynomials, an entrywise
degree bound, and the exact linear coefficient.  The remaining Chevalley edge
is precisely the standard integral root-string coordinate formulas and their
numerical degree bound; no equality of reductive groups is claimed.

## Integral Chevalley root-string formula adapter (2026-08-02)
The actual normalized root family is now connected to the polynomial adapter
through an explicit based-string formula, not through assumed coordinate
polynomials.  `IntegralChevalleyRootStrings` derives representation, degree,
linear coefficient, bounded data, truncated-exponential equality, primitive
coordinate, pullback surjectivity, and closed immersion.  Standard integral
Chevalley theory must still instantiate the displayed divided-power formula
and unit terminal coefficient for every source representation.  The two
numerical torus ranges and SGA 3 reduced-overlap step are not claimed.

## AE.3 easy numerical range (2026-08-02)
For actual standard-subtorus character restrictions, common generic basis, and
actual Lie operators satisfying the standard `SL₂` weight bound,
`AE3EasyRangeTorusRecovery` derives modular nondivisibility from `p>2s`,
constructs the existing finite `PLieRecoverableTorusData`, and proves faithful
represented-torus equality from equality of Lie actions.  Constructing these
actual source data from Vasiu's root datum remain open.  In the mixed range,
rank-one `E/F` kernel recovery is verified and multi-root character assembly is
reduced to the exact indexed `StandardRootSignatureDescentInterface` on the
explicit candidate intersections.

## AE.3 normalized-root cone (2026-08-02)
Actual Chevalley formula families with a common integral Lie root matrix are
proved equal over every extension algebra; their explicit coordinate pullbacks
and represented root subgroup functors agree.  Reductive overlap equality is
not established; the exact common-ambient big-cell theorem remains external.

## Timeout rescue correction (2026-08-02)
This section supersedes the former big-cell claim above.  Rank-one positions
and positions within a supplied labelled string decomposition are verified;
the labels, multi-root signature theorem, and integral descent remain source
inputs.  Mixed-range represented-torus equality is open.  Normalized root-family
and root subgroup functor equality are verified from common root matrices and
supplied Chevalley formulas, but reduced-overlap group equality is open.  The
SGA 3 wrapper was quarantined.  Square-zero unit conjugation and projector
image/kernel splitting are verified; projector replacement is conditional on
kernel triviality modulo the next layer, and smooth realization is open.

## Corrected AE.3 closure block (2026-08-03)
The public cone contains the corrected `AUT^{ss}` special-fibre comparison,
actual nilpotent torus-Lie congruence induction, and an explicit finite
coordinate-algebra equalizer. The former fake Hopf record has been replaced by
an exact affine-group descent/effectivity interface indexed by that equalizer
and the actual overlap diagram. **Claim 5.9.2 is reduced to explicitly named
AUTss, maximal-torus, SGA 3, Hopf-descent, smoothness, reductivity, and
closure-density inputs.** The concrete endpoint consumes the selected case's
overlap evidence; source-specific Vasiu objects remain to be instantiated.


## Good-Hodge product status (2026-08-03)

The product reduction represented by an exact source-indexed quasi-product/Segre interface; the final output is assembled in Lean.  This is not classified as a fully internal proof of Vasiu §6.5.1.


## Classical cover and residual target repair (2026-08-03)

The simple classical cover constructors assemble actual candidate groups,
group homomorphisms, integral alternating forms, submodule lattices and PEL
centralizers, relative to explicitly indexed standard property theorems; no
interface outputs the final cover.  The quasi-product group/datum and
Deligne/reflex/integral portions remain exact source interfaces, while the
linear product form, lattice and Segre map are constructed internally.  The new
`ClassicalAdjointFactorization` recursively assembles a nonempty finite family,
and `goodHodgeCover_classicalAdjoint` exports the resulting full cover.  The
preabelian source and target normalizations are distinct, and the residual
`D_n^H` transfer is load-bearing for the final target integral canonical model.

## Final good-cover semantic repair (2026-08-03)

Claim 5.9.5 is now formalized in one fixed `HodgeCoverTheory`; output records
cannot choose their own predicates or adjoint/derived/reflex operations.  The
common and nontrivial `A_l` actions are definitionally constructed, Dynkin case
selection is computed from the type, and the PEL/two-torus data proves an actual
output field.  The result remains relative to candidate-indexed Deligne,
reflex, representation, integral-model, and central-extension theorems.  GST
§8.2.4 is factored into four exact interfaces and is classified as a source
reduction.  Problem 5.9.4 is separately the conditional derived-centre chain of
`MoonenDerivedCentreCore`; see `MOONEN_FINAL_ADJUDICATION.md`.


## Final type-faithfulness audit (2026-08-03)

The Claim 5.9.5 cone now uses group-valued adjoint and derived operations.
Adjoint identifications are group isomorphisms; derived isogenies are group
homomorphisms satisfying the fixed `IsIsogeny` predicate; and reflex-field
compatibility is equality in one fixed reflex-field-object type.  The corrected
PEL carrier is definitionally the original carrier.  The nontrivial `A_l`
central-extension theorem has no arbitrary map: it applies to
`aNontrivialCentralMap` and requires its actual two-torus/PEL diagram.

Final classifications:
- Problem 5.9.4: **conditional proof relative to named SGA 3
  quotient/properness/closure theorems**.
- Claim 5.9.2: **proved for the formalized corrected AE.3 source package,
  relative to named standard interfaces**.
- Claim 5.9.5: **proved for the formalized nonempty finite-product classical adjoint
  package, relative to named Deligne, PEL, reflex-field, integral-model,
  central-extension, and iterated quasi-product interfaces**.
- Residual preabelian passage: **assembled from the general finite-product classical good Hodge
  cover and four typed GST target interfaces; target geometry remains an exact
  source boundary**.
