# Current checked frontier: 2026-10-06 recursive marked-lift tower

The existing StandardModularLevelNine.tower R n is now canonically the actual recursive simultaneous whole P/Q tripling-lift scheme tower. The generic induction and its concrete level-nine specialization preserve transitions, marked sections, coefficient/scaling maps, exact next coordinates, and the original level-three moduli and arithmetic base maps.

Final specialization passed 2026-10-06 00:53:33 UTC. The final focused dependency closure contains 72 project modules: 61 exact reused tuples and 11 current accepted checks. All 42 named recursive/specialization axiom closures use only propext, Classical.choice and Quot.sound. Two original generic linter warnings remain; no full-project build or CI acceptance is claimed.

The repeated higher-3-power whole-fibre construction gap is closed. The level-nine base/moduli and exact generic-level comparisons, intrinsic full torsion-basis interpretation, arbitrary prime-to-p cofinal source, quotient/EP/healthiness/canonical-descent and final pre-abelian-model gates remain open. Pure 3-power levels are not a cofinal prime-to-p subsystem. No arbitrary-N, binary group-law, CM or Va3-interface expansion was started.

See [the exact endpoint and five-part source audit](docs/RECURSIVE_MARKED_TRIPLING_TOWER_2026-10-06.md) and [focused evidence](verification/recursive-marked-lifts-20261006/INDEX.json).

## Historical record retained unchanged

Everything below is historical and does not supersede the current checked frontier above.

# Current Frontier

## Current mathematical frontier: 2026-10-03, completed trisection-fibre round

The selected one-step and two-marking whole-fibre comparisons are checked. For every existing `UniformTrisection.TowerLevel L`, `VasiuICM.UniformTrisection.TowerLevel.trisectionFibreOverIso` identifies Spec(L.T) with the whole scheme-theoretic fibre of the constructed projective morphism above its marked P section, over Spec(L.S). `twoMarkingFibreOverIso` identifies Spec(L.T2) with the product of the P and Q lift fibres over that same base. The actual coefficient/scaling maps, both projections and all four next-level coordinates are preserved. Discriminant-unit premises are derived from existing level data.

This is the current controlling summary. The historical text below is retained verbatim and does not supersede it.

| Dependency | Current status |
| --- | --- |
| Actual universal projective cubic, properness, smoothness, zero and negation | Checked in the preceding published rounds |
| Actual projective tripling-formula morphism | Checked; identification as multiplication in an ambient group is open |
| Fixed-rational-base underlying zero fibre | Checked at c66f082, over its original base |
| One-step marked fibre and two-marking product | Checked in this round, with actual projection and next-level coordinate laws |
| Ambient group, categorical group kernel and full intrinsic basis | Open |
| General prime-to-p cofinal tower, actual all-level source and quotient comparison | Open |
| Actual Artin/reflex-norm special-point reciprocity and canonical descent | Open |
| Extension property/healthiness and final Target M output | Open |

Evidence: 29 focused passing checks, 62 matched project/configuration inputs, 61 printed declaration closures using only `propext`, `Classical.choice` and `Quot.sound`; seven earlier linter/deprecation warnings are retained. No whole-project build or CI acceptance is claimed. The source pin remains Lean 4.28.0 / Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.

See [the exact endpoint report](docs/UNIFORM_TRISECTION_FIBRES_2026-10-03.md) and [the verification index](verification/uniform-trisection-fibres-20261003/INDEX.json). Proof expansion stops at this completed bounded endpoint.

---

## Historical published record

The following content is the previously published record, preserved exactly as historical context.

# Current Frontier

Only this first section is current.  Every later top-level section is a superseded
frontier, kept as history and headed "Superseded frontier" (audit N13).

## Controlling Checkpoint: 2026-09-28 (iteration 4, closed)

Roadmap gates closed: **0/17** (unchanged).  Details: `docs/ITERATION_04_LOG.md`.

Iteration 4 removed the finite-level extension property of the base and cover models from the
Va3 6.2.3 transfer path (the output side still uses one; item 3 below):

* **T1** — `CorrectedPreabelianTransferData` no longer demands finite-level EP: the base carries
  its generic isomorphism, finite-level smoothness and an all-level cover with EP; the cover's
  all-level EP is derived by relative normalization (`TransferCoverFromBase`).
* **T2a** — `Conditional/AllLevelHeckeSource`: the all-level ambient object with its genuine
  action (derived from the all-level EP); the normalizer of the level acts on the finite model by
  descent.
* **T2b.1** — the Va3 6.2.3 source model is the base change of the all-level cover `𝓜₁`
  (field `coverAllLevel`); `SourceExtensionData.sourceEP` is a theorem.
* **T2b.2** — `Va3Lemma623SourceData.hEP` (with `hrestrict`) is replaced by
  `J : Va3AmbientIntegralData P` (integral ambient action + uniqueness of maps into
  `M_{O_(v₂)}`); uniqueness is proved from separatedness (`hom_ext_of_isSeparated`).  No
  `Conditional/Va3*` declaration mentions `BaseFiniteLevelEP` except the producer-side
  constructor `ofFiniteLevelEP`.
* **Build time** — the core module is split into six modules; two kernel hotspots fixed; the
  affected cone builds in about 33 minutes with three parallel jobs.

Live frontier (iteration 5), the remaining wrong-level inputs of the chain:

1. finite-level group actions: `P.baseGenericAction`, `J.action` (ambient) and
   `H.ambientGenericAction` (target) — to be replaced by translations through the all-level
   ambient `𝓜` (`AllLevelHeckeSource`, a map `𝓜₁ ⟶ 𝓜`, the descended component mapped into `𝓜`);
2. finite type of the all-level component: `Va3SourceIntegralComponent.sourceComponent_smooth`
   — its consumers move to the compact quotient `𝒞_p/ℋ₀` and to healthy regularity;
3. output side: the compact-quotient EP input `Va3CompactQuotientExtensionPropertyDescent` and
   the old-ICM conclusion of the transfer theorem — to be restated with `IsFiniteLevelOfICM`.

Then: corrected Remark 3.2.15 at the all-level object, quasi-compactness, the Hecke action on the
tower, and the `Sh_{K(3ⁿ)}` comparison (K-CERT).

Estimate for smooth-class M1: about 11–22 substantial cycles.

## Superseded frontier: 2026-09-27 (iteration 4 after T2a; premature close, superseded)

Roadmap gates closed: **0/17** (unchanged).

* `CorrectedPreabelianTransferData` no longer demands finite-level EP: the base carries its
  generic isomorphism, finite-level smoothness and an all-level cover with EP; the cover's
  all-level EP is derived by relative normalization (`TransferCoverFromBase`).
* The false finite-level EP is localized in two explicit residuals:
  - `Va3Lemma623SourceData.hEP : D.BaseFiniteLevelEP` (EP on the finite ambient `M`), used by
    `baseIntegralAction` and about 40 declarations downstream;
  - `SourceExtensionData.sourceEP` (EP on a base change of the finite cover `M₁`), produced
    by `sourceEP_of_coverEP` from `CoverFiniteLevelEP`.

* T2a: `Conditional/AllLevelHeckeSource` — the all-level ambient object with its genuine
  action (derived from the all-level EP); the normalizer of the level acts on the finite model
  by descent, without finite-level EP.
* Third wrong-level input identified: `Va3FiniteAdelicMapCompatibility.baseGenericAction`
  (a full-group action on the finite level).

Live frontier (T2b, iteration 5): move the component construction to the all-level object.  Introduce an
all-level source structure (carrier, projection to finite level, EP, generic identification,
prime-to-`p` action, generic equivariance, compact-open quotients), take the component `𝒞_p`
and its action from it, and rewrite `Va3SourceIntegralComponent` / `SourceExtensionData`
around it, so that both `hEP` and `sourceEP` disappear.  Then corrected Remark 3.2.15 and
quasi-compactness.  Beyond: the Hecke action on the tower and the `Sh_{K(3ⁿ)}` comparison.

Estimate for smooth-class M1: about 11–23 substantial cycles.

## Superseded frontier: 2026-09-26 (iteration 3, closed)

Roadmap gates closed: **0/17** (unchanged).

Iteration 3 (details in `docs/ITERATION_03_LOG.md`):

* `Vasiu/StandardModularIntegralLevelNineScheme`: `Spec(LevelNine)` as a scheme, with an étale,
  finite, surjective morphism to the integral level-three model.
* **Uniform trisection step** (level-independent, no Kummer formulas per level):
  - `Foundations/PolyNormalForm`: a verified normal-form engine.
  - `Foundations/TripleFormula{Checks,}`: multiplication by three.
  - `Vasiu/UniformTrisection{Data,IsogenyChecks,SlopeCheck,Generic,}`: `3P' = R` for any
    affine `R` with `y_R ≠ 0` and `R` not 2-torsion, through the 3-isogeny.
  - `Vasiu/UniformTrisectionStep`: the finite étale trisection algebra, one point or two.
  - `Foundations/IndependenceLift`.
* **The recursive tower** `Vasiu/UniformTrisectionTower`, `Vasiu/StandardModularIntegralTower`:
  `Y(3ⁿ⁺²)` for all `n`, each step finite étale, fibrewise basis of order `3ⁿ⁺²`.
* **`Y(27) → Y(9)`**: `Vasiu/StandardModularIntegralLevelTwentySeven{,Fibre}` (étale, finite,
  free, surjective; fibrewise level-27 structure over the level-9 one).
* Terminology: the level-nine and level-27 results are *fibrewise* modular interpretations.

Live frontier:
* scheme packaging of the tower, and realisation of all lifts above level nine;
* the comparison with `Sh_{K(3ⁿ)}` (K-CERT);
* the connection to the carrier and the adelic action;
* quasi-compactness in the finite-level predicate, when the corrected M1 signature is wired;
* the transfer lane (relative normalization, `descendedStabilizerAction`, retyping
  `CorrectedPreabelianTransferData`, `ofGeometry` hitting the corrected witness);
* the Hecke lane.

## Historical Checkpoint: 2026-09-25 (iteration 2, closed)

Roadmap gates closed: **0/17** (unchanged). The production still carries `hep`,
`baseModel_isICM`, `coverModel_isICM` and the old `TargetMConclusion`.

Iteration 2 (details and estimate in `docs/ITERATION_02_LOG.md`):

* `Foundations/CodimOneExtension` — ring maps into `A[1/π]` extend uniquely over `A` if they do
  at the minimal primes over `πA`; applies to smooth algebras over a DVR.
* `Conditional/Va3ComponentKernelInvariance` — compact-kernel invariance of `C_p → M_{O_(v₂)}`
  from separatedness; `compactQuotientToAmbient` no longer depends on finite-level EP.
* **`Y(9) → Y(3)` end to end** over integral `Y(3)` for every base ring:
  `Vasiu/StandardModularIntegralLevelNine` (étale, finite, free, surjective on spectra,
  universal marking, fibrewise level-nine structure, geometric fibres), built on
  `Foundations/KummerNormalForm`, `Foundations/CubeRootExtension`,
  `Vasiu/StandardModularLevelNine{Data,ChecksP,ChecksQ,Fibre,Structure}` and
  `Vasiu/StandardModularIntegralUniversalCurve`.
* Corrections: integral `Y(3)` over `ℤ_(p)` is a domain; `Smooth` does not force finite type.

Live frontier: family-level moduli interpretation (levels 3 and 9); connecting the level-nine
cover to the tower/carrier objects and the adelic action; a scalable `N → NM` route (donor group
law or general Kummer/Weil-pairing theory); `descendedStabilizerAction` without EP (needs the
relative-normalization identification of `C_p`); Remark 3.2.15; wiring `ofGeometry` into a
corrected witness; quasi-compactness in the finite-level predicate (deferred for rebuild cost).

## Historical Checkpoint: 2026-09-24

Iteration 1 review, mathematical gaps and iteration estimate:
`docs/ITERATION_01_REVIEW_2026-09-24.md`.

**K-CERT and M1 remain open; the M1 endpoint is still not instantiable with real
data.** The 2026-09-22 audit showed its target asserts the extension property of a
finite-level model, which fails for non-compact modular curves.

Newly proved or corrected (details in `TASK_STATE.md`): the corrected predicates
`ICMGeometry.AllLevelCoverWithEP` / `ModelGeometryBoundary.IsFiniteLevelOfICM`, the
corrected target `TargetMConclusionSourceFaithful` and GST 8.2.4 statement, EP descent
along split morphisms (the true part of Va3 3.2.3.1 6)), flatness and surjectivity of the
limit of an affine étale tower (`realizationBelow` no longer takes `hsurj`/`hflat`),
transition surjectivity from quotient projections, the smooth test class as a flat
reduced test class, and extensible pairs with the statement of Va3 3.2.3.2 a).

Second round (same day): the pro-étale clause of Va3 3.2.3 2) is a **theorem** of the
limit clause and the finite étale tower, at every level below `H₀`
(`FiniteLevel.isVasiuProEtaleCover_proj`, via flatness of limits of towers with affine
transitions, `ProEtale.FiniteEtaleTower.limit_hom_flat_of_affineHom`).  It and
`model_flat` are no longer carrier fields: the K-CERT residual
`ActualModularPrimeToPTowerSource` has nine clauses.  The production's finite member
`𝓜/K(N)^p` satisfies the corrected ambient clause `IsFiniteLevelOfICM` from the carrier
and the generic identification alone, without `hep`
(`ActualModularProductionInput.productionBaseModel_isFiniteLevelOfICM`).

Third round (same day): the extension property ascends to relative normalizations
(`NormalizationLifting`, `NormalizationAllLevelCover`; the lifting clause `hex` is now a
theorem for generically normal test classes, the smooth class included).  Since the Hodge
cover and the target model are relative normalizations of the base model, their corrected
clauses follow from the base's (`TransferCoverFromBase`, `TransferTargetFromBase`), and the
corrected Va3 6.2.3 transfer theorem reduces to its geometric content
(`Va3Lemma623SourceFaithfulTransferTheorem.ofGeometry`).  For the carrier-based modular
production the extension-property content comes from the carrier alone
(`ofPrimeToP_sourceFaithfulTransfer`).

Next, in order (supersedes the list below where they differ): (a) the `geometry` argument of
`ofGeometry` without finite-level extension properties; (b) `hrestrict` for the modular
datum; (c) retype `CorrectedPreabelianTransferData`; (d) Tiers C and D.

Previous list:

1. Retype the inputs `baseModel_isICM` / `coverModel_isICM` of
   `CorrectedPreabelianTransferData` to `IsFiniteLevelOfICM`, and reprove the Va3 6.2.3
   component step (`Va3ComponentNormalization`) with the extension property on the
   all-level objects: the generic Hecke action must be extended on `𝓜`, not on the finite
   ambient model.
2. Feed `productionBaseModel_isFiniteLevelOfICM` into the retyped spine (step 1), so
   that `hep` leaves the live endpoint; the same for `coverModel_isICM`.
3. Level-indexed generic objects for the modular boundary (items 2c and 7); these need
   Tier C item 3.

## Historical Checkpoint: 2026-09-21

**K-CERT and M1 remain open.** The current source takes an actual modular
full-model source package; it does not yet construct that package. Historical
claims below about a constructed carrier or closed endpoint refer to
conditional constructors, not existence of the required inputs.

Newly proved: actual principal congruence levels form an identity-neighborhood
basis for every prime. `isLimitOfLevels_of_principal` now uses the proved
cofinality internally and no longer takes `hcof`. Also proved: uniqueness of
normalization lifts for flat reduced tests over a domain; integrally closedness
inside a localization at non-zero-divisors; an affine normalization lift with
both its base equation and its prescribed generic restriction.

Next: identify those affine lifts with the actual relative-normalization
charts, prove compatibility on overlaps and glue. The precise outstanding
statement is the `hex` premise of
`GenericDominance.normalizationLiftsHealthyRegular_of_extends`. The hypothesis
must come from normality/flatness of the actual tests, not a new source field.

The actual independent modular tower, flatness/surjectivity of its affine
limit, full generic identification and full-source endpoint are still open.
`AffineLevelTowerRealization` is reconstruction from an existing quotient
system, not the independent producer. The already-proved healthy-regular
action extension is conditional on EP and does not establish continuity.

Focused proofs and source checks pass; exact levels are recorded in
`TASK_STATE.md`. No whole-project build or downstream milestone regression.

## Historical Checkpoints

**Roadmap:** K-CERT round, mathematical checkpoint 2026-09-20: **the live M1
path no longer takes an opaque `ModularPrimeToPICM` argument.**  Full account:
`K_CERT_ROUND_REPORT.md`; the field-by-field audit is
`K_CERT_PART_A_FIELD_AUDIT.md`.  New modules
`RequestProject/Vasiu/StandardModularPrimeToPCompactOpenLevels.lean`,
`RequestProject/Vasiu/StandardModularActualPrimeToPCarrier.lean`,
`RequestProject/Vasiu/StandardModularActualPrimeToPProduction.lean`; no existing
module was modified.

## Closed this round

* **[Va3, §2.1] for the prime-to-`p` point group** — `primeToPGroup` is a
  topological group, locally compact and totally disconnected (three theorems
  replacing three instance fields).
* **The production's compact open levels are actual** —
  `modularPrimeToPPrincipalLevel` (the existing
  `standardModularAdjointPrimeToPAwayFromPLevel`, as a `CompactOpenSubgroup`),
  with `modularPrimeToPPrincipalLevel_antitone` supplying `fineLevel_le`.
* **The carrier** — `actualModularPrimeToPICM` and
  `ActualModularPrimeToPSource.carrier`, with Parts C (derived full EP), D
  (finite-level geometry), E (anti-vacuity) and B (generic wiring at the exact
  production index) as theorems at the actual carrier.
* **The endpoint** — `targetMConclusion_ofActualModularSource`.
* **The obstruction** — `levelThree_proj_not_isIso`: no `ModularPrimeToPICM` can
  be a finite-level truncation, so the residual clauses genuinely concern the
  pro-object.

## Live frontier after this round

The twelve pro-object clauses of [Va3, 3.2.3 1), 2), 3)] listed in
`K_CERT_ROUND_REPORT.md` (the model, the action, the compact-open quotient
system, the smooth tower, faithful flatness, the pro-étale clause, the
projective-limit clause, the level-wise extension clause, the level-three
identification and the anti-vacuity witness), plus the ambient-pair round's
unchanged residuals downstream of the carrier.  K-CERT is **not** closed.

---

# Superseded frontier — Revision 5.40 (2026-09-20)

**Roadmap:** Revision 5.40, mathematical checkpoint 2026-09-20: **the production
ambient is now an explicit pair `(𝓜 , 𝓜/H₀)`.**  Full account:
`VA3_AMBIENT_PAIR_ROUND_REPORT.md`.  New modules
`RequestProject/Conditional/FullAmbientModelPair.lean`,
`RequestProject/Vasiu/StandardModularVa3AmbientPair.lean`,
`RequestProject/Vasiu/StandardModularVa3AmbientPairConsumers.lean`; no existing
module was modified.

## Closed this round

* **The ambient pair interface.**  `FullHeckeICM.FullAmbientPair` (generic) and
  `StandardModularActualProduction.ModularAmbientPair` (modular): a full
  prime-to-`p` object `𝓜`, a compact open subgroup `H₀` below its base level, the
  finite member `𝓜/H₀` and the quotient projection.  Everything but the carrier
  and the generic identification of [Va3, 3.2.3 1)] is derived — the full-object
  predicate on one side, Mathlib `Smooth`, `LocallyOfFiniteType`, `QuasiCompact`,
  `Surjective`, healthy regularity and the finite-étale transitions on the other.
* **The two finite-type consumers are migrated.**  Over `ofAmbientPair` the
  strict-henselization component geometry
  (`ambientOverStrict_isLocallyNoetherian_ofAmbientPair`) and Va3 6.2.3's
  compact-quotient clauses (`deckQuotient_smooth_ofAmbientPair`,
  `correctedHeckeInputs_ofAmbientPair`) are fed the finite member.
* **The public endpoint has no `Smooth 𝓜`.**
  `targetMConclusion_ofAmbientPair` consumes the pair; the old
  `targetMConclusion_ofFullObject` and
  `baseModel_isICM_iff_isFullICM_and_smooth` survive only as the audit.
* **Guards.** `ModularAmbientPair.not_smooth_fullModel`,
  `ModularAmbientPair.separation`, on top of the retained level-three and
  non-discreteness regressions.

## Live frontier after this round

The pair endpoint's residual is the **extension property of the finite member**
`𝓜/H^p_fine` ([Va3, 3.2.3 3)] read at a finite level), refutable at level three
and therefore a constraint on the production's level.  It is load-bearing at
exactly two live sites — `Va3FiniteAdelicMapCompatibility.baseIntegralAction`
and `StandardModularVa3BaseModelQuotient.va3TBase` — and Part D of the round
report states the exact theorem types that would remove it: descent of the
prime-to-`p` action along the quotient projection for elements normalising `H₀`
(a consequence of the pair's universal property, but a change to a frozen 6.2.3
statement), and the conditional transfer of the extension property from `𝓜` to
`𝓜/H₀` along the pro-étale projection.

---

# Superseded frontier — Revision 5.39 (2026-09-19)

**Roadmap:** Revision 5.39, mathematical checkpoint 2026-09-19 (third round):
**the full prime-to-`p` object and its finite compact-open quotients are now
separated at the level of predicates.**  Full account:
`VA3_FULL_OBJECT_PREDICATE_SEPARATION_ROUND_REPORT.md`.  New modules
`RequestProject/Conditional/FullPrimeToPCanonicalModel.lean`,
`RequestProject/Conditional/HealthyRegularGenericActionExtension.lean`,
`RequestProject/Vasiu/StandardModularVa3FullObjectPredicate.lean`; no existing
module was modified.

## Closed this round

* **A source-faithful predicate for the full object.**
  `ICMGeometry.IsFullPrimeToPCanonicalModel` (flat, surjective, quasi-compact,
  generic identification, EP) and its boundary form
  `ModelGeometryBoundary.IsFullPrimeToPCanonicalModel`.  It contains no Mathlib
  `Smooth` and no `LocallyOfFinitePresentation`.
* **Va3's full object satisfies it from the source clause alone.**
  `FullPrimeToPICM.isFullPrimeToPCanonicalModel` and, at the modular production
  index, `baseModel_isFullICM_of_genericIso`: the only input is the generic
  identification of [Va3, 3.2.3 1)].
* **The residual defect is now a single named Prop.**
  `baseModel_isICM_iff_isFullICM_and_smooth`: for the full object, the live
  production clause is *equivalent* to the source-faithful predicate together
  with `Smooth 𝓜`, and the latter is refutable
  (`not_baseModel_isICM_full_of_action_nondiscrete`).
* **The architectural defect is a theorem.**
  `not_exists_productionInput_baseModel_eq_of_action_nondiscrete`: no
  `ActualModularProductionInput` can have Va3's full object as base model when
  the prime-to-`p` action is non-discrete.
* **Cover side.** `coverModel_isFullICM_of_genericIso` and
  `not_coverModel_isICM_full_of_action_nondiscrete`.
* **The EP action-extension argument never needed smoothness.**
  `ICMGeometry.extendGenericActionOfHealthyRegular` runs it from healthy
  regularity; `extendGenericAction_eq_ofHealthyRegular` is the compatibility
  bridge.
* **Finite-level geometry as derived theorems.**
  `FullPrimeToPICM.finiteLevelGeometry`, `level_isHealthyRegular`, and their
  modular forms.

## Live frontier after this round

The field types of `ActualModularProductionInput` and
`CorrectedPreabelianTransferData` still read `IsIntegralCanonicalModel` for the
ambient object.  Migrating them is blocked by exactly two *genuine* source
theorems, both of which need a finite-type ambient where the repository
currently uses the full object:

1. local noetherianity / local connectedness of the ambient over the strict
   henselization (`ambientModelOverStrict_isLocallyNoetherian`) — source-correct
   for `𝒞_p/ℋ₀`, not for `𝒞_p`;
2. Va3 6.2.3's smoothness clause for `𝒞_p/𝒽₀`
   (`deckQuotientDerived_smooth`) — the quotient must be taken to a compact-open
   level.

The next round's program is the *ambient-pair split* of the 6.2.3 assembly:
`𝓜` carrying EP/flatness/quasi-compactness, `𝓜/H₀` carrying smoothness of
finite type, with the deck quotient and the component analysis routed through
the finite level.  A secondary identified step is enlarging the modular
boundary's healthy-regular test class beyond `smoothTestClass`, so that
`T.IsHealthyRegular 𝓜` (Va3's "regular formally smooth") is available without
Mathlib smoothness.

---

# Superseded frontier — Revision 5.38 (2026-09-19)

**Roadmap:** Revision 5.38, mathematical checkpoint 2026-09-19 (second round):
**the live frontier is the production carrier, not Va3 Lemma 6.2.3.**  Va3 6.2.3
is closed at the corrected compact open subgroup `H₀⁺ = ⟨K(3), δ⟩`: all
seventeen source fields, the deck quotient and deck torsor, the nontriviality of
the transfer, `hproj`, `hbaseLevelCorrectedDerived`, `hequivCorrectedDerived` and
the adelic topological-group clauses of [Va3, §2.1] are theorems, and the only
wiring structure that survives, `Va3WiringInputs`, has the single field
`hqcBase`.  Sections below the first horizontal rule are historical where they
conflict with this checkpoint; in particular every wiring field named there
other than `hqcBase` (`hproj`, `hqc`, `hsurj`, `hft`, `htop`, `htd`, `hlc`,
`baseAction`, `hbaseLevel`, `hequiv`, `htopFull`, `hlcFull`, `htdFull`) has been
eliminated and is a theorem.

## Closed this round

Full account: `VA3_FULL_MODEL_QUASICOMPACT_ROUND_REPORT.md`.  New modules
`RequestProject/Conditional/FullPrimeToPQuasiCompact.lean`,
`RequestProject/Vasiu/StandardModularVa3PrimeToPFullProduction.lean`; extended
module `RequestProject/Vasiu/StandardModularVa3PrimeToPLevelAudit.lean`.

* **Quasi-compactness of the full prime-to-`p` model is a theorem.**
  `FullHeckeICM.FullPrimeToPICM.quasiCompact_model`: `𝓜 ⟶ Spec O` is
  quasi-compact, from the two halves of [Va3, 3.2.3 2)] — the levels below `H₀`
  are of finite type, the transitions between them are finite hence affine, and
  `𝓜` is their projective limit (`isLimitOfLevels`, restricted to the cofinal
  subsystem below `H₀` by `CompactOpenSubgroup.inf`) — through Mathlib's
  inverse-limit theorem `Scheme.compactSpace_of_isLimit`.  No finite level
  replaces `𝓜` and no new hypothesis was introduced.
* **The production base is restored to the full model.**  `ofPrimeToPFull`,
  `va3WiringInputsFull`, `baseTower_isNonconstant_full`,
  `honestM1WitnessCorrectedFull`, `targetMConclusion_ofPrimeToPFull`: the
  ambient model of the modular production is Va3's `𝓜`, its tower is the
  carrier's own compact-open tower, and both Va3 6.2.3's quasi-compactness
  clause and the nonconstancy of the tower are theorems.
* **Hostile audit of the finite-level shortcut.**  `isIso_of_icm_comparison` and
  `not_icm_at_two_comparable_levels`: two comparable finite levels are never
  both integral canonical models of the same generic object compatibly with the
  transition, so the retained finite-level clause cannot be repaired by moving
  to a finer level, and no theorem of the carrier gives the extension property
  at any finite level.  The finite-level route is classified **conditional**.
* **The full-model clause is reduced to two ingredients.**
  `baseModel_isICM_full_of_smooth_of_genericIso`: the generic-fibre
  identification `𝓜_K ≅ Sh` of [Va3, 3.2.3 1)], and Mathlib's `Smooth` for `𝓜`.
  Surjectivity, the extension property and quasi-compactness are theorems.

* **The smoothness strengthening is refutable.**  New module
  `RequestProject/Conditional/FullPrimeToPFinitePresentation.lean`:
  `exists_level_retraction_of_lfp` (local finite presentation of the limit makes
  it a retract of one finite level), `exists_level_action_trivial_of_lfp` (hence
  a whole compact open level acts trivially), `not_smooth_model`,
  `not_isIntegralCanonicalModel_model`, and at the modular index
  `not_baseModel_isICM_full_of_action_nondiscrete`.

**Not achieved.**  Neither production route is closed, and this checkpoint does
not claim otherwise.  The base-model clause of `ActualModularProductionInput` is
stated with the finite-level predicate `ICMGeometry.IsIntegralCanonicalModel`,
whose extension-property field is refuted at the level-three finite level and
whose Mathlib-smoothness field is refuted at the full model as soon as the
prime-to-`p` action is non-discrete.  The indicated repair — restating that
clause with the source predicate `FullHeckeICM.FullPrimeToPICM`, plus a carrier
clause `action_nondiscrete` — changes the signature consumed by the closed
Va3 6.2.3 machinery and was not carried out this round; see section 4 of the
round report.  Also still open: an actual `ModularPrimeToPICM`, the
generic-fibre identification, and the [Va3, 6.1.2] clauses for the Hodge cover.

---


# Superseded frontier — Revision 5.37 (2026-09-19)

**Roadmap:** Revision 5.37, mathematical checkpoint 2026-09-19 (the field `K`
of Va3 6.2.3 is unconditional at the actual modular production index, and the
quasi-compactness clause of Va3 6.2.3 is shown to be exactly quasi-compactness
of the ambient model `𝓜`).  Sections below the first horizontal rule are
historical where they conflict with this checkpoint.

## Closed this round

Full account: `VA3_HPROJ_AMBIENT_QC_ROUND_REPORT.md`.  New modules
`RequestProject/Vasiu/StandardModularVa3AmbientQuasiCompact.lean`,
`RequestProject/Vasiu/StandardModularVa3DescendedQuasiCompact.lean`.

* **`hproj` is a theorem and is wired in.**  The already proved
  `va3WiringInputs_hproj` (`StandardModularActualProductionProjection.lean`,
  previously imported by nothing) is now imported by the production index; the
  field `hproj` has been deleted from `Va3WiringInputs` and `va3K` consumes the
  theorem.  No replacement assumption, and no downstream repair was needed.
* **The quasi-compactness clause is ambient quasi-compactness.**
  `quasiCompact_descendedComponent_iff_baseModel`: Va3 6.2.3's clause for the
  Mumford-descended component `𝒞_p` holds if and only if
  `𝓜 ⟶ Spec O_(v)` is quasi-compact.  The forward direction uses integrality
  of `𝒞_p ⟶ 𝓜_{O_(v₂)}` and base-change stability; the converse uses
  surjectivity of that morphism and right cancellation.
* **Reduced caller signature.**  `Va3WiringInputs` now has only `hqcBase`
  (quasi-compactness of `𝓜`) and `baseAction`; the former field `hqc` survives
  as a derived theorem of the same name and statement.
* **[Va3, §2.1] removed from the Hecke input bundles.**  `Va3CorrectedHeckeInputs`
  and `Va3FullHeckeInputs` no longer carry `htopFull`, `hlcFull`, `htdFull`:
  all three are theorems about `G₂(𝔸_f)`, and their consumers use the theorems
  directly.

**Not achieved.**  Quasi-compactness of `𝓜 ⟶ Spec O_(v)` itself: the
integral-canonical-model predicate does not supply it, and the carried
compact-open tower does not assert that its projections are affine.  Also
still open: `baseAction`, `hbaseLevel`, `hequiv`, nonconstancy of the base
compact-open tower, and the production input itself.

---


# Superseded frontier — Revision 5.36 (2026-09-18)

**Roadmap:** Revision 5.36, mathematical checkpoint 2026-09-18 (the caller
scaffolding of the honest M1 witness is deconditioned as far as the present
architecture allows: every clause of [Va3, §2.1] is a theorem at the modular
index, and so are the finite-type clause and surjectivity of the Hodge-cover
model).  Sections below the first horizontal rule are historical where they
conflict with this checkpoint.

## Closed this round

Full account: `VA3_WIRING_DECONDITIONING_ROUND_REPORT.md`.  New modules
`RequestProject/Foundations/FiniteAdeleLocallyCompact.lean`,
`RequestProject/Vasiu/StandardModularAdelicLocalCompactness.lean`.

* **The finite adele ring of `ℚ` is locally compact.**
  `locallyCompactSpace_finiteAdeleRing_rat`, the smallest dependency closure of
  the authorized FLT donor instance
  `NumberField.AdelicHaar.locallyCompactSpace_finiteAdeleRing`
  (`Definitions/Def_NumberField_AdelicHaar.lean`, commit
  `aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`), specialized to `ℤ ⊂ ℚ`; see
  `FLT_REUSE_LEDGER.md`.  The earlier statement that this was unavailable is
  withdrawn.
* **[Va3, §2.1] is a theorem in full.**  `toricIdeleGroup_locallyCompact` and
  `fullAmbientGroup_locallyCompact`, from the compact open integral levels of
  the two ambient point groups.
* **`hsurj` and `hft` are theorems.**  `va3WiringInputs_hsurj` (from
  `normalizationModel_isICM` and `icm_surjective`) and
  `descendedComponent_locallyOfFiniteType`.
* **Reduced caller signatures.**  `Va3WiringInputs` now has only `hproj`,
  `hqc`, `baseAction`; `Va3CorrectedHeckeCore` only `hbaseLevel`, `hequiv`.  No
  replacement wrapper or assumption was introduced.

**Not achieved.**  `hproj`: it constrains the `Classical.choose` witness of the
Hodge-cover ICM existential, which the ICM predicate does not pin down; the
next bridge is to carry that generic-fibre identification as data on the
transfer carrier.  `hqc`: its object is the infinite-level Hodge-cover model,
whereas the available quasi-compactness is for the finite-level quotients of
the strong prime-to-`p` carrier `ModularPrimeToPICM`; the next bridge is to
connect `ActualModularProductionInput` to that carrier.  Also still open:
`baseAction`, `hbaseLevel`, `hequiv`, nonconstancy of the base compact-open
tower, and the production input itself.

---


# Superseded frontier — Revision 5.35 (2026-09-18)

**Roadmap:** Revision 5.35, mathematical checkpoint 2026-09-18 (the corrected
compact level is consumed: the assembled transfer is provably nontrivial, the
honest M1 witness needs no Va3 6.2.3 argument, and the five clauses Va3 6.2.3
asserts about `𝒞_p/𝒽₀` are theorems).  Sections below the first horizontal rule
are historical where they conflict with this checkpoint.

## Closed this round

Full account: `VA3_CORRECTED_LEVEL_CLOSURE_ROUND_REPORT.md`.  New modules
`RequestProject/Vasiu/StandardModularVa3HonestM1Corrected.lean`,
`RequestProject/Vasiu/StandardModularVa3DeckQuotientDerived.lean`,
`RequestProject/Vasiu/StandardModularAdelicTopologicalGroup.lean`,
`RequestProject/Vasiu/StandardModularVa3RedundantWiringClauses.lean`,
`RequestProject/Concrete/AffineGroupPointsTopologicalGroup.lean`,
`RequestProject/Foundations/QuasiCompactRightCancel.lean`.

* **The transfer is nontrivial.**
  `hasNontrivialTransfer_va3SourceDataProducerCorrectedFinal`: the corrected
  compact-quotient projection is not invertible, hence neither is the assembled
  projection of the target normalization onto the compact level.
* **The honest M1 witness at the corrected level.**
  `honestM1WitnessCorrectedFinal`: only nonconstancy of the base compact-open
  tower remains, besides the caller wiring bundles.
* **Va3 6.2.3's clauses about `𝒞_p/𝒽₀`.**  `deckQuotientDerived` and its
  smoothness, local finite type and quasi-compactness; the reduced bundle
  `Va3CorrectedHeckeCore` with `toInputs` and `honestM1WitnessCorrectedCore`.
* **[Va3, §2.1] as a theorem, except for local compactness.**
  `AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology` and
  `totallyDisconnectedSpace_evaluationTopology`, instantiated at `𝔾ₘ(𝔸_f)` and
  `G₂(𝔸_f)`; total disconnectedness of the finite adele ring is proved from
  scratch (`nonarchimedeanAddGroup_of_valued`,
  `totallyDisconnectedSpace_of_valued`,
  `totallyDisconnectedSpace_finiteAdeleRing`).
* **Redundant wiring clauses.**  `va3WiringInputs_htop`, `va3WiringInputs_htd`,
  `descendedComponent_locallyOfFiniteType` (the clauses `htop`, `htd`, `hft`).

**Not achieved.**  Local compactness of `FiniteAdeleRing ℤ ℚ` and of the
ambient point groups; the wiring inputs `hproj`, `hqc`, `baseAction`, `hsurj`;
the clauses `hbaseLevel`, `hequiv`; nonconstancy of the base compact-open
tower; the production input itself.

**Next items.**  (i) Local compactness of the ambient point groups, for which
the coordinate-evaluation topology must first be identified with the topology of
a closed subspace of a finite power of `𝔸_f`, and `𝔸_f` itself must be shown
locally compact.  (ii) The remaining wiring inputs, chiefly the `𝓜`-coordinate
naturality equation `hproj` of the field `K`.

---


# Superseded frontier — Revision 5.34 (2026-09-17)

**Roadmap:** Revision 5.34, mathematical checkpoint 2026-09-17 (third round:
Va3 6.2.3's field `V` — Remark 3.2.15 at the constructed compact level — is a
theorem, at every index; fifteen of the seventeen fields are internal).
Sections below the first horizontal rule are historical where they conflict
with this checkpoint.

## Closed this round: Remark 3.2.15, hence the field `V`

Full account: `VA3_FIELD_V_REMARK3215_ROUND_REPORT.md`.  New modules
`RequestProject/Conditional/Va3Remark3215FromExtensionProperty.lean`,
`RequestProject/Conditional/Va3Remark3215CompactLevelDerived.lean`,
`RequestProject/Conditional/Va3CompactQuotientRealizationIndependence.lean`.

* **[Va3, Remark 3.2.15] as a theorem.**
  `ICMGeometry.Remark3215.isOpenImmersion_of_generic_clopen` and
  `isClosedImmersion_of_generic_clopen`: a morphism between two integral
  canonical models whose generic fibre is an open and a closed immersion is
  itself an open and a closed immersion.  The only inputs are the field `N`,
  generic-fibre density, and the extension property of the two models.
* **The field `V`.**
  `Va3EffectiveGaloisComponentDescent.va3Remark3215CompactLevelOpenClosed_of_icm`
  instantiates it at the compact-level morphism `𝒞_p/𝒽₀ ⟶ 𝓜_{O_(v₂)}`; no new
  source datum is consumed, so `V` stops being a caller field at every index.
* **Fifteen of seventeen.**  `va3SourceDataProducerCorrectedWithV` supplies all
  fields except `T` and `F`.
* **`T` and `F` are level-invariants.**
  `va3CompactQuotientExtensionPropertyDescent_of_comparison`,
  `va3CompactQuotientProFinite_of_comparison`: both remaining clauses transport
  along the comparison isomorphism of any two realizations of `𝒞_p/𝒽₀`, so they
  depend only on the compact open level.

**Not achieved.**  `T` ([Va3, 3.2.3.1 6)]) and `F` ([Va3, 2.9, 3.2.2 1)]).  For
`T` the obstruction is identified precisely in the round report (extending the
deck torsor of a healthy regular test scheme across a codimension-one special
fibre).  For `F` the missing step is the **integral** identification of the
abstract Mumford-descended component with the concrete integral level-three
model; the concrete deck quotient is already known to be finite
(`isFinite_deckQuotientProj`), and only the generic identification is available
so far.

**Next items.**  (i) The integral identification of the descended component with
the concrete level-three model, which closes `F`.  (ii) `T`, for which a new
mathematical input is needed.

---


**Roadmap:** Revision 5.33, mathematical checkpoint 2026-09-17 (the corrected
compact level `H₀⁺ = ⟨K(3), δ⟩` now *has* an actual, genuinely nontrivial
finite-level quotient of the integral level-three model, and Va3 6.2.3's field
`G` is reduced to one invertibility statement).  Sections below the first
horizontal rule are historical where they conflict with this checkpoint.

## Closed this round: the corrected level quotient, and the residue of `G`

Full account: `VA3_CORRECTED_LEVEL_QUOTIENT_ROUND_REPORT.md`.  New modules
`RequestProject/Conditional/FiniteLevelQuotientFactorization.lean`,
`RequestProject/Vasiu/StandardModularCorrectedCompactQuotient.lean`,
`RequestProject/Conditional/Va3CompactLevelSingletonEmbedding.lean`,
`RequestProject/Vasiu/StandardModularVa3FullGenericEmbeddingSingleton.lean`.

* **[Va3, §3.4.5] as a transport principle.**
  `IsFiniteLevelQuotient.of_factorization` (and its converse
  `to_factorization`): when the action of a level `H` factors, through a
  homomorphism onto a group `Δ`, into a `Δ`-action, a quotient by all of `Δ` is
  a quotient by `H`.
* **The corrected level has an actual quotient.**
  `isFiniteLevelQuotient_correctedCompactOpen`, `correctedCompactQuotient`: the
  integral order-two deck quotient of the level-three model is an actual
  finite-level quotient by `H₀⁺`, with the full universal property against all
  scheme targets.  It is genuinely nontrivial:
  `c_notMem_invariantSubalgebra` (the coordinate `C` is not deck-invariant) and
  `correctedCompactQuotient_rat_proj_not_isIso` (over `ℚ` the projection is the
  degree-two cover-to-adjoint morphism).
* **The corrected quotient satisfies the continuity clause.**
  `RequestProject/Vasiu/StandardModularCorrectedQuotientEtale.lean`: the
  Artin–Tate lemma gives finite type, hence noetherianity, of the deck
  invariants, hence finite presentation of the cover over them, hence
  `etale_deckQuotientProj` and `isVasiuProEtaleCover_deckQuotientProj` — the
  projection is finite étale and a Vasiu pro-étale cover.
* **Field `G` reduced to one translate.**
  `subsingleton_orbitComponent_of_connected`,
  `isIso_genericFibreMap_componentInducedCompactQuotientToAmbient`,
  `va3CompactLevelGenericClosedEmbedding_of_translate_isIso`, and at the
  modular index `va3HFullDeck_orbitComponent_subsingleton`,
  `va3GFullDeck_of_translate_isIso`: with a connected target generic Shimura
  variety the Hecke-translate coproduct collapses, so `G` follows from
  invertibility of the generic fibre of a **single** translated compact-level
  morphism.

**Not achieved.**  That single input is not supplied: it needs the abstract
Mumford-descended component of `ActualModularProductionInput` to be identified
with the concrete integral level-three model, and the production input is still
caller-supplied.  `T`, `F`, `V` remain caller fields for the reasons recorded
in the previous round.

**Next items.**  (i) Identify the descended component at the actual production
index with the concrete integral level-three model, so that the corrected
quotient of this round becomes the field `R` of the production datum.  (ii)
With that, supply the single-translate invertibility input and bank `G`, then
re-derive `T`, `F` and `V` at the corrected level.

---

# Superseded frontier — Revision 5.32 (2026-09-16)

**Roadmap:** Revision 5.32, mathematical checkpoint 2026-09-16 (Va3 6.2.3's
field `G` proved **impossible** on the corrected compact quotient; `T`, `F`,
`V` deliberately not re-banked; transfer nontriviality settled in both
branches).  Sections below the first horizontal rule are historical where they
conflict with this checkpoint.

## Closed this round: the deck obstruction to Va3 3.2.14

Full account: `VA3_FIELD_G_DECK_OBSTRUCTION_ROUND_REPORT.md`.  New modules
`RequestProject/Conditional/Va3CompactLevelEmbeddingObstruction.lean`,
`RequestProject/Vasiu/StandardModularVa3FullGenericEmbeddingObstruction.lean`.

* **`G` fails on the corrected quotient, as a theorem.**  If the
  compact-quotient projection `𝒞_p ⟶ 𝒞_p/𝒽₀` is invertible, the field `G`
  forces every automorphism of the target generic Shimura variety over the
  reflex field commuting with the generic comparison to be the identity
  (`va3CompactLevelGenericClosedEmbedding_deckAut_eq_id`).  The field `P`
  supplies such automorphisms for every ambient element whose image acts
  trivially on the ambient model
  (`ambientAction_targetGenericToBaseChange_invariant`), so `G` is `IsEmpty`
  in the presence of a deck class
  (`isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck`,
  `va3GFull_isEmpty_of_deck`, `va3GFull_isEmpty`).
* **The fix is located precisely.**
  `va3CompactLevelGenericClosedEmbedding_of_isIso` reduces `G` to invertibility
  of the compact-level generic map; that can only happen for a compact open
  subgroup containing the deck class, where `R.proj` is provably not
  invertible.  Constructing the *integral* quotient of `𝒞_p` by the order-two
  deck action is therefore mandatory, not optional.
* **Transfer nontriviality is settled both ways.**  At the production level the
  transfer output is invertible (`va3FullHecke_not_hasNontrivialTransfer`); in
  the branch where `𝒽₀` meets a nontrivial determinant class it is not
  (`va3FullHecke_transfer_not_isIso_of_chi`, from the new general converse
  `targetNormalizationCompactQuotientProjection_not_isIso`).
* **Accounting unchanged: 13 of 17.**  `T`, `F`, `G`, `V` remain caller fields;
  nothing was banked through `IsIso R.proj` this round.


**Roadmap:** Revision 5.31, mathematical checkpoint 2026-09-16 (Va3 6.2.3's
fields `H`, `R`, `P` rebuilt over the *full* prime-to-`p` ambient group and
re-banked; `T`, `F` withdrawn).  Sections below the first horizontal rule are
historical where they conflict with this checkpoint.

## Closed this round: the component-label fallacy, and the repaired `H`, `R`, `P`

Full account: `VA3_H_R_P_FULL_ACTION_REPAIR_REPORT.md`.  New modules
`RequestProject/Vasiu/StandardModularDeckTargetAction.lean`,
`StandardModularVa3FullHeckeStabilizer.lean`,
`StandardModularVa3QuotientNontriviality.lean`,
`StandardModularVa3FullCompactQuotient.lean`,
`StandardModularVa3FullFiniteAdelicMap.lean`,
`StandardModularVa3FullProducer.lean`.

* **The diagnosis is now a theorem.**  `componentLabelTrivial_not_autTrivial`:
  at the exact production level the toric component-label action is trivial and
  the automorphism group of the same target scheme over the same base still
  contains a non-identity involution — the deck involution of the fine
  level-three cover.  Triviality of the label action does *not* imply
  triviality of the scheme action.
* **Field `H` rebuilt** over the actual ambient group
  `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` with the actual compact open subgroup
  `toricTargetPrimeToPFiniteAdelicLevel p hp 3` and an action combining the
  class-set relabelling with the deck (determinant) part; the action is proved
  non-trivial wherever the level-three determinant character is
  (`va3HFull_genericAction_ne_one`).  The determinant character is an explicit
  parameter, documented as source data of [Va3, §3.2.3(1)].
* **Field `R` rebuilt** over that `H` and that compact open subgroup
  (`va3TargetComponentCompactQuotientDataRFull`), together with the dichotomy
  `va3RFull_dichotomy`: if `𝒽₀` meets a nontrivial determinant class then *no*
  field `R` has invertible projection
  (`va3RFull_proj_not_isIso_of_chi`, `finiteLevelQuotient_proj_not_isIso_of_action_ne_one`,
  the extension property being proved faithful by `extendGenericAction_ne_one`);
  otherwise `𝒽₀ ⊆ ker χ` and the projection is the identity — now attributable
  to an identified source-level hypothesis about the actual group and level
  rather than to any replacement of the ambient group.
* **Field `P` rebuilt** over the whole group.  The field type
  `Va3FiniteAdelicMapCompatibility` was migrated from the unsatisfiable kernel
  clause to the clause its consumers actually use — triviality of the *action*
  of the image of `𝒽₀` — and `va3FiniteAdelicMapCompatibilityPFull` supplies it
  for the actual homomorphism `G₂(𝔸_f) ⟶ G^{ad}(𝔸_f)`, the compact-open clause
  being **proved** from `toricTargetPrimeToPFiniteAdelicLevel_mapsTo_adjoint`.
* **Accounting.**  `va3SourceDataProducerFullHecke` supplies **13 of 17**
  fields internally: the baseline `E`, `C`, `I`, `A`, `hrestrict`, `N`, `hp2`,
  the conditional `K`, `Q`, `SFF`, and `H`, `R`, `P` over the full ambient
  group.  Caller fields: `T`, `F`, `G`, `V`.  The conservative
  `va3SourceDataProducerBanked` (10 of 17) is retained, as are the old
  producer, its fields and `not_hasNontrivialTransfer`, all labelled
  regressions for the rejected toric-only specialization.

**Not achieved, with reasons recorded in the report.**  A *nontrivial* compact
quotient is still not constructed: it needs the quotient of the **integral**
descended component by an order-two action, available so far only as the
*generic* cover-to-adjoint quotient.  `T` and `F` are therefore not restored,
since their only derivation runs through `IsIso R.proj`.  Work on `G`, `V`
remains suspended: the constructed generic comparison at this index is still
the surjective degree-two quotient onto the adjoint model rather than an
immersion into it.

**Next items.**  (i) Build the level-three determinant character
`𝔸_f^× → ℤ/2` from `𝔸_f^× = ℚ^×_{>0} × Ẑ^×` and the proved residue map
`integralFiniteAdeleModThree`.  (ii) Weaken the `P` clause to the action form
and rewire its two consumers.  (iii) Construct the integral compact quotient by
the deck class.

---

# Superseded frontier — Revision 5.29 (2026-09-16)

**Roadmap:** Revision 5.29, mathematical checkpoint 2026-09-16 (Va3 6.2.3's
fields `T` and `F` internal at the actual production index; the transfer at
that index proved trivial).  Sections below the first horizontal rule are
historical where they conflict with this checkpoint.

## Closed this round: `T`, `F`, and the triviality of the transfer

Full account: `VA3_FIELDS_T_F_ROUND_REPORT.md`.

* **Field `T`** was narrowed to the single instance the component step of
  Va3 6.2.3 actually consumes (`Va3CompactQuotientExtensionPropertyDescent`),
  the old general pro-etale clause being kept and proved to imply it.  At the
  actual index the narrow clause is a theorem with no caller argument, because
  the compact-open level acts trivially on `C_p`, so the compact-quotient
  projection is an isomorphism.
* **Field `F`** (pro-finiteness of that projection) is a theorem at the actual
  index for the same reason.
* `va3SourceDataProducerFull` now supplies **fifteen of the seventeen** fields
  internally; only `G` (Va3 3.2.14) and `V` (Remark 3.2.15) remain.
* **`not_hasNontrivialTransfer`**: at the actual modular production index the
  Va3 6.2.3 transfer output is an isomorphism, so the nontriviality clause of
  `honestM1WitnessFull` is *refuted*, whatever `G` and `V` are.  The index is
  degenerate: the toric class set is a singleton, the Hecke-translate index is
  a singleton (`va3H_orbitComponent_subsingleton`), and the compact quotient
  is not a quotient.

**Not achieved, with reasons recorded in the report.**  `G` is not proved and
there is concrete evidence against it at this index (the generic compact-level
morphism is the repository's proved-non-invertible toric-target-to-adjoint
degree-two quotient; the refutation chain is identified but not formalized).
`V` is not derived; the derivation route from the already available
normal-flat generic-clopen extension theorem and ICM uniqueness is written out
step by step in the report.  `ActualModularProductionInput` is still entirely
caller-supplied: the arbitrary-full-level producers proposed as donors do not
exist in this repository or in the pinned Mathlib.

**Next item.**  Either execute the four-step derivation of `V` from `G`
recorded in the report, or — more usefully — revisit the modular realisation
itself, since the ambient model of the production datum is the adjoint model
and the toric target maps *onto* it rather than into it, which is the wrong
direction for Va3 3.2.14.

---

# Superseded frontier — Revision 5.28 (2026-09-15)

**Roadmap:** Revision 5.28, mathematical checkpoint 2026-09-15 (Va3 6.2.3's
fields `H`, `R`, `P` wired at the actual production index).  Sections below the
first horizontal rule are historical where they conflict with this checkpoint.

## Closed this round: the actual production index consuming `H`, `R`, `P`

Full account: `VA3_FIELDS_H_R_P_WIRING_ROUND_REPORT.md`.  New module
`RequestProject/Vasiu/StandardModularActualProductionIndex.lean`.

* The modules constructing Va3 6.2.3's fields `H`
  (`StandardModularVa3TargetStabilizer`), `R`
  (`StandardModularVa3TargetCompactQuotient`) and `P`
  (`StandardModularVa3FiniteAdelicMap`) at the actual modular production datum
  were not consumed by any producer of `Va3Lemma623SourceData`.  They now are.
* **Field `N` at the exact production test class** is proved with no caller
  argument (`va3NormalFlatGenericClopenExtensionN`): the actual boundary
  interprets healthy regularity by the smooth test class, and the target
  reflex-prime ring is the discrete valuation ring `ℤ_(p)`
  (`targetLocalRing_isDVR`).
* **`va3SourceDataProducerFull`** is Va3 6.2.3's source package at the actual
  production datum with thirteen of the seventeen fields internal — `E`, `C`,
  `I`, `A`, `K`, `Q`, `H`, `R`, `P`, `hrestrict`, `N`, `SFF`, `hp2` — leaving
  `T`, `G`, `V`, `F` to the caller.  All endpoints depend only on `propext`,
  `Classical.choice`, `Quot.sound`.

**Side audit.**  `FLT_FULL_LEVEL_PRODUCER_AUDIT.md` records that the FLT
arbitrary full-level package machinery is *not present* in this repository or
environment (only the copied closures of `docs/FLT_REUSE_LEDGER.md` are), so no
donor closure could be built or adapted; the note pins down the four concrete
interface items an eventual adapter would have to hit.

**Next item.**  The four remaining Va3 6.2.3 fields at the actual production
index: `T` (descent of the extension property along Vasiu pro-étale covers,
which rests on purity of the branch locus, still `Open`), `G`, `V` and `F`.  The
`𝓜`-coordinate equation inside `K`, the ambient topological-group properties of
[Va3, §2.1], the finite-type clause for the descended component and the ambient
Hecke action of [Va3, §3.2.3(1)] remain narrow source inputs.

---

# Superseded frontier — Revision 5.27 (2026-09-15)

**Roadmap:** Revision 5.27, mathematical checkpoint 2026-09-15 (the Jacobian
criterion).  Sections below the first horizontal rule are historical where they
conflict with this checkpoint.

## Closed this round: the last input of Va3 6.2.3's field `N`

Full account: `VA3_FIELD_N_JACOBIAN_ROUND_REPORT.md`.  New modules
`RequestProject/Foundations/JacobianIndependence.lean`,
`RequestProject/Foundations/RegularQuotientIndependent.lean`,
`RequestProject/Foundations/StandardSmoothRegular.lean` and
`RequestProject/Verified/SmoothRegularStalksUnconditional.lean`.

* **The Jacobian criterion is proved at an arbitrary prime** (no rationality of
  the point is used): differentiating a putative dependence
  `s · f i₀ = a + ∑ j, c j · f j` (`a ∈ P²`, `s ∉ P`) with the partial
  derivatives and reducing modulo `P` produces a nonzero vector in the kernel of
  the jacobian matrix over the domain `k[x_ι] ⧸ P`, contradicting `det ∉ P`
  (`jacobian_no_relation`).
* **The quotient of a regular local ring by sequentially independent elements is
  regular** (`isRegularLocalRing_quotient_span_prefix_of_independent`), by
  iterating the one-element statement.
* Hence **a standard smooth algebra over a field is a regular ring**
  (`isRegularRing_of_isStandardSmooth`), and through the ported reduction to the
  standard smooth case, **`SmoothFieldFiberRegularStalksInput` is a theorem**
  (`smoothFieldFiberRegularStalksInput`).
* Consequently every statement of the previous round loses its hypothesis:
  smooth over a discrete valuation ring ⇒ regular local rings, the stalks of a
  smooth `O`-scheme are regular hence domains, and **Va3 6.2.3's field `N` for
  the smooth test class is unconditional**
  (`normalFlatGenericClopenExtension_smoothTestClass_unconditional`).

* The dimension restriction disappears as well: **smooth over an arbitrary regular ring ⇒
  regular local rings** (`isRegularLocalRing_atPrime_of_smooth_over_regular`,
  `isRegularRing_of_smooth_over_regular`).

**Next item.**  The remaining fields of `Va3Lemma623SourceData` are the
Shimura-theoretic ones: `H` is blocked on the canonical Shimura Hecke action, the
`𝓜`-coordinate equation inside `K` remains a source input, and `T` (descent of
the extension property along Vasiu pro-étale covers) needs effective descent of
morphisms along pro-finite covers together with stability of the healthy regular
test class under them — which rests on the purity of the branch locus, still
recorded as `Open`.

---

# Superseded frontier — Revision 5.26 (2026-09-14)

**Roadmap:** Revision 5.26, mathematical checkpoint 2026-09-14 (later round:
"smooth over a discrete valuation ring ⇒ regular local rings").  Sections below
the first horizontal rule are historical where they conflict with this
checkpoint.

## Closed this round: the last geometric input of field `N`, and two build repairs

Full account: `VA3_FIELD_N_SMOOTH_STALKS_ROUND_REPORT.md`.  New modules
`RequestProject/Foundations/LocalizationQuotientAtPrime.lean`,
`RequestProject/Foundations/SmoothGenericFibreRegular.lean`,
`RequestProject/Foundations/SmoothOverDVRRegularStalks.lean` and
`RequestProject/Conditional/Va3SmoothStalksRegular.lean`.

* The checked-out tree did **not** build: `Foundations/RegularLocalCut.lean` had
  two elaboration errors and `External/FLT/SmoothRegular/EtaleLocalization.lean`
  hit a deterministic timeout inside a `defeq` search.  Both are repaired (the
  latter by supplying explicit arguments: 286 s timeout → 13 s), and the whole
  library builds again (8940 jobs, no `sorry`, no custom axioms).
* **Regularity ascends from the fibres to a smooth algebra over a discrete
  valuation ring**: for `A` smooth over `O` and `p` a prime of `A`, `A_p` is
  regular — the generic-fibre case through the smooth `Frac O`-algebra `A[1/ϖ]`,
  the special-fibre case through the flat local ascent over the regular local
  ring `O` with special fibre `(A ⧸ m_O A)_p`
  (`isRegularLocalRing_localization_atPrime_of_smooth_dvr`).
* Scheme level: all local rings of a smooth `O`-scheme are regular, hence domains
  (`isRegularLocalRing_stalk_of_smooth`, `isDomain_stalk_of_smooth`), so **Va3
  6.2.3's field `N` for the smooth test class**
  (`normalFlatGenericClopenExtension_smoothTestClass_of_smoothFieldInput`) now
  has exactly one hypothesis left.

**Next item.**  That single hypothesis is `SmoothFieldFiberRegularStalksInput`:
*a smooth algebra over a field has regular localizations*.  The ported closure
reduces it to the standard-smooth case and proves the étale, artinian-reduced and
polynomial-ring cases; the missing step is the Jacobian criterion — independence,
in the cotangent space of the local ring, of the `c` defining equations of a
standard smooth presentation with invertible jacobian.  `H` remains blocked on
the canonical Shimura Hecke action, and the `𝓜`-coordinate equation left in `K`
remains a source input.

---

# Superseded frontier — Revision 5.25 (2026-09-14)

**Roadmap:** Revision 5.25, mathematical checkpoint 2026-09-14 (the geometric
inputs of Va3 6.2.3's field `N`).  Sections below the first horizontal rule are
historical where they conflict with this checkpoint.

## Closed this round: the flatness input of field `N`, and regular local rings

Full account: `VA3_FIELD_N_REGULARITY_ROUND_REPORT.md`.  New modules
`RequestProject/Foundations/FlatGenericDensitySchemes.lean`,
`RequestProject/Foundations/RegularLocalRing.lean` and
`RequestProject/Conditional/Va3FlatGenericFibreDensity.lean`.

* The affine density core is **globalised**: for a flat morphism `f : Y ⟶ Spec O`
  the locus where a nonzerodivisor of `O` is invertible is dense in `Y`
  (`dense_basicOpen_appTop_of_flat`, via the affine-local transfer of the `Flat`
  morphism property), hence **the generic fibre of a flat scheme over an
  arithmetic discrete valuation ring is dense**
  (`denseRange_genericFibreProj_of_flat`).  The density hypothesis of field `N`
  for the smooth test class is therefore a theorem
  (`normalFlatGenericClopenExtension_smoothTestClass_of_domainStalks`).
* The regular-local-ring theory the previous frontier named as absent from pinned
  Mathlib is built: embedding dimension, the Nakayama dictionary with generating
  sets of `m`, Krull's height bound, and **`IsRegularLocalRing.isDomain`: a
  regular local ring is a domain** (fields and discrete valuation rings are
  recorded as regular, so the notion is not vacuous).
* Consequently field `N` for the smooth test class now needs only Va3's own
  regularity hypothesis
  (`normalFlatGenericClopenExtension_smoothTestClass_of_regularStalks`).

**Next item.**  "Smooth over a discrete valuation ring ⇒ regular local rings",
the single remaining hypothesis of field `N` on the smooth test class; it needs
regularity of smooth algebras over a regular base.  `H` remains blocked on the
canonical Shimura Hecke action, and the `𝓜`-coordinate equation left in `K`
remains a source input.

---

# Superseded frontier — Revision 5.24 (2026-09-13)

**Roadmap:** Revision 5.24, mathematical checkpoint 2026-09-13 (Va3 6.2.3's
field `N`).  Sections below the first horizontal rule are historical where they
conflict with this checkpoint.

## Closed this round: Va3 6.2.3's field `N`

Full account: `VA3_FIELD_N_ROUND_REPORT.md`.  New modules
`RequestProject/Foundations/NormalSchemeComponents.lean`,
`RequestProject/Foundations/GenericClopenGrouping.lean` and
`RequestProject/Conditional/Va3NormalFlatClopenExtensionFromInputs.lean`.

* The infrastructure the previous frontier named as the blocker is built: a
  locally noetherian scheme with domain stalks (normality in the form the
  argument consumes) has clopen, pairwise disjoint irreducible components, equal
  to its connected components, each an **integral** open subscheme.
* Those components are **grouped** along a morphism from a dense open part to a
  coproduct of schemes: each component gets a well-defined summand index, and the
  resulting opens are a pairwise disjoint open cover over which the morphism
  decomposes.
* `normalFlatGenericClopenExtension_of_inputs` — **field `N` is a theorem** given
  four separated source-level inputs (open generic point, local noetherianness,
  domain stalks, dense generic fibre) plus stability of the test class under open
  subschemes.
* `genericInclusion_isOpenImmersion` discharges the first input over a discrete
  valuation ring, and `normalFlatGenericClopenExtension_smoothTestClass`
  discharges three of them for the smooth test class.
* `RequestProject/Foundations/FlatGenericDensity.lean` proves the **affine core**
  of the remaining flatness input: for a flat algebra over a base ring, the locus
  where a nonzerodivisor of the base is invertible is dense in its spectrum.

**Accounting.**  Va3 6.2.3 fields at the corrected modular production index:
`E`, `A`, `C`, `I`, `hrestrict`, `hp2`, `SFF` (surjective cover model), `K` (one
equation), `Q` (given `K`), and **`N` for a test class with the two remaining
geometric properties**; seven remain (`H`, `R`, `P`, `T`, `G`, `V`, `F`).

**Next item.**  The two remaining hypotheses of
`normalFlatGenericClopenExtension_smoothTestClass`: "smooth over a discrete
valuation ring ⇒ domain stalks" (needs regular local rings, absent from pinned
Mathlib) and "flat over a discrete valuation ring ⇒ dense generic fibre", whose
affine core is now proved and whose globalisation needs the affine-local transfer
of the `Flat` morphism property.  `H`
remains blocked on the canonical Shimura Hecke action, and the `𝓜`-coordinate
equation left in `K` remains a source input.  The construction of an actual
`ModularPrimeToPICM`, and of the adjoint integral canonical model that
`ActualModularProductionInput` takes as input, remain open.

---

# Superseded frontier — Revision 5.23 (2026-09-13)

**Roadmap:** Revision 5.23, mathematical checkpoint 2026-09-13 (Va3 6.2.3's
fields `K` and `Q` at the corrected production).  Sections below the first
horizontal rule are historical where they conflict with this checkpoint.

## Closed this round: Va3 6.2.3's fields `K` and `Q` at the corrected production

Full account: `VA3_FIELD_K_Q_ROUND_REPORT.md`.  New module
`RequestProject/Vasiu/StandardModularVa3BaseChangeCompatibility.lean`.

* **Field `K`, clause 1 is now a theorem**: `genericSemilinearMap_one` proves it
  at the identity Galois element for an arbitrary datum, and
  `genericSemilinearMap_eq_of_subsingleton` proves the whole clause whenever
  Va3's reflex-generated Galois group is trivial — which it is at every modular
  index, all reflex fields being the computed field `ℚ`.
* **Field `K`, clause 2 is split and half proved**: `targetAmbientMap_struct`
  proves its `Spec O_(v₂)` coordinate unconditionally, so
  `targetAmbientMap_eq_of_proj` reduces the clause to the single `𝓜`-coordinate
  naturality equation of Va3 3.2.14--3.2.15 (the generic restriction of
  `ν : 𝓜₁ → 𝓜` is Deligne's generic Shimura functoriality morphism).
* `va3BaseChangeCompatibilityK` — **field `K` at the corrected production
  datum with exactly one caller argument**, that equation.
* **Field `Q`**: `trivialGaloisBase_effectiveDescent` proves that over the
  trivial reflex-generated Galois base the component descent datum is effective
  (the component itself is the quotient), and
  `va3EffectiveGaloisComponentDescentQ` supplies the field at the corrected
  production datum, with `K` as its only argument.

**Accounting.**  Va3 6.2.3 fields at the corrected modular production index:
`E`, `A`, `C`, `I`, `hrestrict`, `hp2`, `SFF` (surjective cover model),
`K` (one equation) and `Q` (given `K`); eight remain (`H`, `R`, `P`, `N`, `T`,
`G`, `V`, `F`).

**Next item.**  `H` — Va3's prime-to-`p` component stabilizer with its natural
Hecke action on the target generic Shimura variety and Va3 Lemma 3.3.2's
transitivity — is blocked on the canonical Shimura Hecke action, and was
deliberately not inhabited by a trivial group or trivial action (that would
collapse `R`, `G`, `V`, `F`).  The available routes are `N` (normal-flat
generic-clopen extension for the smooth test class, which needs the
"normal locally noetherian scheme = disjoint union of integral schemes"
infrastructure that pinned Mathlib lacks) and the `𝓜`-coordinate equation left
in `K`.  The construction of an actual `ModularPrimeToPICM`, and of the adjoint
integral canonical model that `ActualModularProductionInput` takes as input,
remain open.

---

# Superseded frontier — Revision 5.22 (2026-09-13)

**Roadmap:** Revision 5.22, mathematical checkpoint 2026-09-13 (corrected
production at the actual generic objects).  Sections below the first horizontal
rule are historical where they conflict with this checkpoint.

## Closed this round: the corrected production datum, and Va3 6.2.3's `C` and `I` on it

Full account: `ACTUAL_PRODUCTION_CI_ROUND_REPORT.md`.

* `StandardModularActualProduction.ActualModularProductionInput` — the source's
  own data at `actualModularBoundary` (the adjoint integral canonical model with
  its compact-open tower, and the Hodge-cover model `𝓜₁` with an actual
  integral, étale, surjective `ν₁ : 𝓜₁ ⟶ 𝓜`), and `transferData`, the corrected
  production transfer carrier over that boundary.
* Va3 6.1.2 at the actual objects: `normalization_isNormalization`,
  `normalization_isVasiuProEtaleCover`, `normalizationModel_isICM`.  **The
  normalization morphism is no longer an isomorphism**: it is one exactly when
  `ν₁` is (`isIso_coverNormalizationMorphism_iff`), and that would force the
  actual Hodge-cover and adjoint generic objects to be isomorphic
  (`cover_iso_adjoint_of_isIso_coverNormalizationMorphism`).
* `StandardModularActualExactPresentation.exactModularBoundaryPresentation` —
  the **argument-free** Va3 6.2.3 component presentation at the exact actual
  package.  Va3's `K₀` clause is now required only at the two indices the
  component step inspects; the adjoint index carries `Spec R^σ`, connected.
* `va3ComponentComparisonC` (**field `C`**) and `va3SourceIntegralComponentI`
  (**field `I`**) at the corrected datum, both with no caller argument, plus
  `va3SourceIntegralComponent_faithfullyFlat` (`SFF`, for a surjective cover
  model) and `va3SourceExtensionDataA` (`A`).
* The collapsed-boundary specializations of `C`, `I`, `SFF` and their producer
  in `StandardModularHeckeVa3Component` are retired (commented out, with the
  reason); the general component machinery is retained.

**Accounting.**  Va3 6.2.3 fields at the corrected modular production index:
**6 / 17** (`E`, `A`, `C`, `I`, `hrestrict`, `hp2`); eleven remain
(`K`, `Q`, `H`, `R`, `P`, `N`, `SFF`, `T`, `G`, `V`, `F`).  Source-faithful
anti-vacuity is unchanged.

**Next item.**  Va3 6.2.3's field `K` (`I.BaseChangeCompatibility`) at the
corrected datum; then `Q`, `H`, `R`, … .  The construction of an actual
`ModularPrimeToPICM`, and of the adjoint integral canonical model that
`ActualModularProductionInput` takes as input, remain open.

---

**Roadmap:** Revision 5.21, mathematical checkpoint 2026-09-13 (actual-boundary
Va3 6.1.2 / 6.2.3).  Sections below the first horizontal rule are historical
where they conflict with this checkpoint.

## Closed this round: the cover normalization and the component presentation at the actual objects

Full account: `ACTUAL_BOUNDARY_VA3_ROUND_REPORT.md`.

* Va3 6.1.2's two cover clauses no longer need invertibility of the
  cover-to-adjoint comparison: a smooth cover model with an actual integral
  morphism to the base model **is** the relative normalization
  (`StandardModularActualCoverNormalization.CoverModelPresentation.toBase_isNormalization`),
  so clauses (i) and (ii) follow from pro-etaleness and the
  integral-canonical-model property of that model, also at
  `actualModularBoundary`.
* The Va3 6.2.3 component presentation is index-aware, and the blanket
  invertibility of Deligne functoriality — refuted at the actual adjoint
  quotient — is gone from the structure.
* `StandardModularActualVa3Component.actualBoundaryPresentation`: the boundary
  carrying the three actual generic objects carries a component presentation,
  given connectedness and the `K0` clause of those three objects.  Over it,
  Va3 6.2.3's fields `C`, `I` and `SFF` are available
  (`actual_va3ComponentComparison`, `actual_sourceIntegralComponent`,
  `actual_sourceIntegralComponent_faithfullyFlat`), with the required
  functoriality isomorphism a theorem at the toric-target-to-cover index
  (`toricToCover_functoriality_hom_isIso`).

**Next item.**  Build an actual `CorrectedPreabelianTransferData` over
`actualModularBoundary` — i.e. move the modular production itself off the
index-blind boundary, supplying a cover-model presentation for its Hodge-cover
model.  After that: the remaining ten fields of `Va3Lemma623SourceData`
(`K`, `Q`, `H`, `R`, `P`, `N`, `T`, `G`, `V`, `F`) at the new index, and the
construction of an actual `ModularPrimeToPICM`.

---



**Roadmap:** Revision 5.20, mathematical checkpoint 2026-09-13 (generic
reconstruction).  Sections below the first horizontal rule are historical where
they conflict with this checkpoint.

## Closed this round: the actual generic Shimura schemes at the exact production indices

Full account: `MODULAR_GENERIC_RECONSTRUCTION_ROUND3_REPORT.md`.

* The three exact indices are frozen and proved pairwise distinct although
  their reflex data agree (`StandardModularExactGenericIndices`).
* The toric class set `ℚ^× \ 𝔸_f^× / H^{tor}` at the exact production level is
  a singleton, and the actual toric-target object (a class-set coproduct of
  copies of the Hodge cover) maps isomorphically to the cover *because of that
  theorem* (`StandardModularExactGenericObjects`, with the load-bearing test
  `codiagonal_not_isIso_of_two` in
  `StandardModularGenericReconstructionRegressions`).
* The actual adjoint object is `Spec R^σ`, the deck invariants of the fine
  level-three coordinate ring, with a finite, integral, deck-coequalizing
  quotient morphism having the universal property and provably **not**
  invertible (`StandardModularAdjointGenericObject`).
* `ModularGenericPackage` / `exactModularGenericPackage` carry exactly these
  three objects and two morphisms; `actualModularBoundary` shows the global
  `ModelGeometryBoundary` indexing can hold them without inventing data,
  because no map of modular Shimura data goes adjoint → cover.
* The round-1 prime-to-`p` object is wired to them: the generic fibre of its
  compact-open quotient `𝓜/H^p(3)` *is* the actual cover object, and `𝓜_K` maps
  to all three (`StandardModularPrimeToPGenericWiring`).

**Next item.**  The transfer carrier `heckeModularTransferData` still uses the
index-blind boundary, because Va3 6.1.2's two cover clauses were proved there
from invertibility of the cover-to-adjoint comparison, which is now refuted at
the actual objects.  Proving Va3 6.1.2 for the actual pro-étale normalization,
and revalidating `C` and `I` over `actualModularBoundary`, is the next step; `K`
remains untouched.

## Closed this round: Va3 6.2.3's fields `C` and `I` at the prime-to-`p` boundary

Full account: `VA3_CI_REINDEXING_REPORT.md`.  This is item (i) of the frozen
order recorded in the previous checkpoint.

* `StandardModularVa3GenericBoundaryComponent.ModularGenericPresentation` — the
  three boundary-level inputs of Va3 6.2.3's component step: a single generic
  object `W` over `Spec ℚ` at the modular reflex prime, its connectedness and
  the source's `K₀` clause for it, and isomorphy of Deligne functoriality.
* For every boundary carrying one: `hK0` (**[Va3, 6.2.3] the `K₀` clause**),
  `va3ComponentComparison` (**field `C`**) and `sourceIntegralComponent`
  (**field `I`**), together with the base-map isomorphy and connectedness
  lemmas they rest on.  The fixed-boundary proofs were *reindexed*, not
  reproved.
* `StandardModularHeckeVa3Component.fixedBoundaryPresentation` — the fixed
  level-three boundary carries a presentation (anti-vacuity), and
  `levelThreeGenericObjectPresentation` shows the generic-object presentation is
  inhabited as well.
* `StandardModularHeckeVa3Component.heckeVa3ComponentComparison`,
  `heckeVa3SourceIntegralComponent`, `heckeVa3SourceExtensionData`,
  `heckeVa3SourceDataProducerExactCI` — `C`, `I` and `A` at the **source-faithful
  production** `heckeModularTransferData X five_le_p`, i.e. over the full
  prime-to-`p` Hecke-equivariant integral canonical model.  With
  `heckeVa3SourceFaithfulFlatness` (**field `SFF`**, from [Va3, 3.2.3 1)]
  surjectivity of `𝓜`), seven of Va3 6.2.3's seventeen fields
  (`E`, `A`, `C`, `I`, `SFF`, `hrestrict`, `hp2`) are now proved at that
  index.

**Remaining caller assumptions introduced.**  A `GenericObjectPresentation` of
`X.genericObject` (the generic fibre of `𝓜` is a connected `ℚ`-scheme whose
components remain geometrically connected over `K₀`) and connectedness of `𝓜`.
Both are Va3's own properties of the full object; neither is claimed to be
derivable from the other clauses of `ModularPrimeToPICM`.

**Not closed.**  (ii) the remaining ten fields of `Va3Lemma623SourceData`
(`K`, `Q`, `H`, `R`, `P`, `N`, `T`, `G`, `V`, `F`) at the new index;
(iii) the construction of an actual `ModularPrimeToPICM` (the prime-to-`p`
modular tower and the extension property at its limit).  `ModularPrimeToPICM p hp`
is still a premise of the modular production.

---


**Roadmap:** Revision 5.18, mathematical checkpoint 2026-09-12 (later round).
Sections below the first horizontal rule are historical where they conflict
with this checkpoint.

## Closed this round: the full object is no longer confused with its finite levels

Full account: `FULL_OBJECT_SMOOTHNESS_SEPARATION_REPORT.md`.

* `VasiuICM.ProEtaleEP.hasExtensionProperty_of_levelwise` — **[Va3, 3.2.3 3)] by
  pro-etale descent**: a model that is the projective limit of a system of
  finite levels, and whose induced finite-level generic morphisms all extend
  uniquely, has the extension property.  With
  `hom_ext_of_isLimit`, `genericFibre_hom_ext_of_isLimit` and the converse
  `levelwise_of_hasExtensionProperty`
  (`RequestProject/Conditional/ProEtaleExtensionPropertyDescent.lean`).
* `VasiuICM.FullHeckeICM.FullPrimeToPICM` — the **source-facing full prime-to-`p`
  Hecke integral canonical model**
  (`RequestProject/Conditional/FullPrimeToPHeckeICM.lean`): faithfully flat
  model, prime-to-`p` action, quotients over all compact opens, [Va3, 3.2.3 2)]
  smoothness **of the finite quotients**, pro-etale realization, projective
  limit clause and the level-wise extension clause.  *No Mathlib `Smooth` of the
  full model.*  Derived: `model_extensionProperty`, `quotient_smooth`,
  `quotient_surjective`, `isICM_quotient_of_ep`, `isICM_of_smooth`.
* `ModularPrimeToPICM` — restructured accordingly: `model_smooth` removed,
  `model_extensionProperty` is now a **theorem** (via `toFull`), and the source
  clauses `model_flat`, `isProEtaleAtBaseLevelData`, `isLimitOfLevels`,
  `levelwiseExtension` are its fields.  New anti-vacuity theorems:
  `witness_action_ne_one`, `witness_not_mem_fineLevel`,
  `fineLevel_lt_levelThree` (an actual *strict* inclusion of actual compact open
  levels).
* `ModularSmoothPrimeToPICM` — the legacy carrier: the full object **plus** the
  Mathlib smoothness of the full model that `ICMGeometry.IsIntegralCanonicalModel`
  demands and that [Va3, 3.2.3 2)] does not supply.  The legacy transfer
  endpoints `heckeModularTransferData`, `heckeModularHonestM1Witness` consume
  this carrier, so the extra hypothesis is visible in their types.

**Not closed.**  `ModularPrimeToPICM p hp` is still a premise of the modular
production: it is not inhabited.  It cannot be inhabited degenerately
(`levelThreeIso` forces the actual level-three quotient, `witness_moves` forces a
nontrivial action), and inhabiting it needs, in order: moduli of elliptic curves
with arbitrary prime-to-`p` level structure over `Z_(p)`; the projective limit
of that tower with the identification of its compact-open quotients; and
Neron-Ogg-Safarevic in the exact shape of the field `levelwiseExtension`.  None
of these is in Mathlib or in this repository.

**Accounting.**  Va3 6.2.3 fields at modular indices: 4 / 17
(`E`, `A`, `hrestrict`, `hp2`); `C`, `I` remain machinery awaiting rewiring.
Source-faithful anti-vacuity: 12 / 14 (not raised: the compact-open tower is
internally nonconstant, but the object carrying it is not constructed).

---

**Roadmap:** Revision 5.17, mathematical checkpoint 2026-09-12.
Sections below the first horizontal rule are historical where they conflict
with this checkpoint.

## Closed this round: the source-faithful modular M1 carrier

The modular production no longer treats the fine level-three modular scheme as
Va3's integral canonical model, and no longer consumes the refuted finite-level
extension property.  Full account: `HECKE_PRIME_TO_P_REPAIR_REPORT.md`.

* `StandardModularGenericBoundary.boundaryOfGeneric` — the modular
  model-geometry boundary with the generic object as a parameter, with Deligne
  functoriality still an isomorphism; and Va3 6.1.2's two deep cover clauses
  (`coverNormalizationMorphism_isVasiuProEtaleCover`,
  `coverNormalizationModel_isICM`) proved there for *every* base integral
  canonical model, from smoothness alone.
* `StandardModularHeckePrimeToPModel.ModularPrimeToPICM` — the full
  prime-to-`p` object: `G^ad(𝔸_f^p)`-action, quotients `𝓜/H^p` over actual
  compact open levels, [Va3, 3.2.3 2)] at a base level, and the [Va3, 3.2.3 1),
  3), 6)] clauses for the full model.  Derived: `toEquivariantICM`
  (`HeckeICM.EquivariantIntegralCanonicalModelData`), `heckeEtaleTower`
  (`HeckeICM.finiteEtaleTowerBelow`), the legacy `baseTower`, and
  `baseTower_isNonconstant` — the latter from the general criterion
  `transition_not_isIso_of_moved_projection`.
* `StandardModularHeckeProduction.heckeModularTransferData`,
  `heckeModularHonestM1Witness` — the production endpoints, whose only
  assumptions are the prime-to-`p` model itself, `5 ≤ p`, and Va3 6.2.3's
  source package.  Guards: `isEmpty_va3LevelThreeExtensionProperty`,
  `not_nonempty_fixedModularProduction`.

**Next items, in the frozen order.**  (i) reindex Va3 6.2.3's fields `C` and `I`
from the fixed level-three boundary to `boundaryOfGeneric` at the prime-to-`p`
model (they are reusable machinery — see item 5 of the report — not results to
re-prove); (ii) the remaining eleven fields of `Va3Lemma623SourceData`
(`K`, `Q`, `H`, `R`, `P`, `N`, `SFF`, `T`, `G`, `V`, `F`) at the new indices;
(iii) the construction of an actual `ModularPrimeToPICM`, i.e. the prime-to-`p`
modular tower and the extension property at its limit.

---

**Roadmap:** Revision 5.16, mathematical checkpoint 2026-09-11 (later round).
Sections below the horizontal rule are historical where they conflict with
this checkpoint.

## Closed this round: Va3 6.2.3's field `I`

* `StandardModularVa3SourceIntegralComponent.sourceIntegralComponent` — Va3
  6.2.3's **integral component `C''_p`**, with both of its generic-fibre
  identifications, is constructed for every transfer datum over the fixed
  modular boundary whose cover model is connected.  Ingredients: the arithmetic
  generic base maps at that boundary are isomorphisms of copies of `Spec ℚ`
  (`sourceBase_genericMap_isIso`), so the base change of the Hodge-cover
  generic Shimura variety along the source base map is Va3's cover-side generic
  object (`exists_coverGenericComparison`), and the generic fibre of the
  base-changed cover model is therefore that object
  (`ambientGenericIso`, `ambientGenericIso_over`).
* `M1Production.fixedModularVa3SourceIntegralComponent` and
  `M1Production.fixedModularVa3SourceDataProducerExactCI` — the same at the
  exact production index: `E`, `A`, `C`, `I`, `hrestrict` and `hp2` of
  `Va3Lemma623SourceData` are now all supplied internally.
* Build repair in `StandardModularLevelThreeEvaluation.lean` (an `ext` step
  that no longer elaborates); the whole project builds again.

**State of the earlier items.**  Va3 6.1.2's two deep cover clauses
(`coverModel_proEtale`, `coverModel_isICM`) are theorems at the fixed modular
boundary (`StandardModularCoverNormalizationTrivial`), resting on the structure
theorem `StandardModularLevelThreePolynomialPresentation.coordinateRingEquiv`
and on the normality of the integral fine level-three model
(`StandardModularLevelThreeIntegrallyClosed`,
`StandardModularLevelThreeModelNormalization`).  The single remaining input of
`M1Production.fixedModularTransferData` is the classical extension property
`Va3LevelThreeExtensionProperty`, and
`StandardModularLevelThreeNoExtensionProperty` proves that **it is false at a
single finite level**: the EP is a property of the pro-étale limit over all
prime-to-`p` levels.

**Next items, in the frozen order.**  (i) the prime-to-`p` level tower above
level three and the extension property at its limit — the honest replacement
for the falsified finite-level `hEP`; (ii) the remaining eleven fields of
`Va3Lemma623SourceData` (`K`, `Q`, `H`, `R`, `P`, `N`, `SFF`, `T`, `G`, `V`,
`F`) at the modular indices.

---


**Roadmap:** Revision 5.15, mathematical checkpoint 2026-09-11.
Sections below the horizontal rule are historical where they conflict with
this checkpoint.

## Closed this round: the normalization clause at the modular component base

* `StandardModularCyclotomicOrderIntegrallyClosed.mem_range_extMap_of_isIntegral`
  — the cyclotomic order `R[X]/(X^2+X+1)` is integrally closed in
  `S[X]/(X^2+X+1)` whenever `2, 3` are units in `R` and `R` is integrally
  closed in `S` (trace `2a - b`, norm `a^2 - ab + b^2`, discriminant identity
  `3b^2 = 4N - T^2`).  Modular instance at `Z_(p) subset Q`, `p >= 5`:
  `modular_range_extMap_eq_integralClosure`.
* `NormalizationOfIntegrallyClosed` — normalizing an already integrally closed
  affine model changes nothing: `fromNormalization` is an isomorphism, hence a
  Vasiu pro-etale cover, and the model itself is the normalization.
* `StandardModularComponentBaseNormalization` — consequently Va3 6.1.2's
  normalization is trivial at the component base `Spec O_(v)[zeta_3]` of the
  fixed tower, and its normalization morphism satisfies the source's pro-etale
  clause.

This is the component-base half of item (ii) below.  The full modular integral
model is a localization of a polynomial extension of this component base; the
structure theorem identifying it as such, and hence `coverModel_proEtale` and
`coverModel_isICM` at the constructed normalization, remain open.

---

**Roadmap:** Revision 5.14, mathematical checkpoint 2026-09-10 (later round).
Sections below the horizontal rule are historical where they conflict with
this checkpoint.

## Closed this round: Va3 6.2.3's `K_0` clause at the fixed modular boundary

* `StandardModularGenericBaseRational` — Va3's arithmetic generic base at the
  modular reflex prime *is* `Spec Q`: the canonical map `Frac(O_(v)) -> Q` is
  bijective (`genericBaseToRat_bijective`, `ratToGenericBase_isIso`), and the
  comparison base map factors as `Frac(O_(v)) -> Q -> K_0`
  (`genericBaseToK0_eq`, `specMap_genericBaseToK0_eq`).
* `StandardModularFixedGenericK0Components.geometrically_connectedSpace_component_fixedGeneric_K0`
  — the source clause at the fixed modular generic scheme itself: every
  connected component of its base change along `Spec K_0 -> Spec Frac(O_(v))`
  is geometrically connected over `K_0`.  Ingredients: the general base-change
  transport `pullbackIsoOfIsoSquare` and the proved componentwise statement for
  `Spec CoordinateRing` over `K_0`.
* `StandardModularVa3K0Clause.hK0_of_fixedBoundary` — **Va3 6.2.3's clause
  "each connected component of `Sh_{H1}(G1,X1)_{E(G2,X2)} K_0` is geometrically
  connected over `K_0`" is now a theorem at the fixed modular boundary**, at the
  exact index at which `Va3GenericComponentComparison` consumes it, for every
  transfer datum over that boundary and every trivial-Galois-base cover
  component.  Supporting facts: any morphism to `Spec Q` from the spectrum of a
  ring admitting a unique `Q`-algebra structure is canonical
  (`hom_to_specRat_unique`), hence the finite Shimura map's arithmetic base map
  is an isomorphism (`genericBaseMap_isIso`), and the cover-side generic object
  over the trivial Galois base is connected
  (`connectedSpace_coverGenericOverExtension`).
* `StandardModularVa3K0Clause.modularVa3ComponentComparisonAtK0OfCoverComparison`
  — the resulting producer of Va3's field `C`: `hK0` is no longer an input, and
  the only remaining input is the cover-side component with its comparison
  isomorphism induced by the finite Shimura morphism.  That input is still
  deliberately not manufactured from the level-blindness of the fixed boundary
  (`StandardModularFixedBoundaryLevelAudit`).

**Next items, in the frozen order.**  (i) the cover-side component comparison,
which requires a level-aware fixed boundary; (ii) Va3 6.1.2's two deep cover
clauses at the constructed normalization (`coverModel_proEtale`,
`coverModel_isICM`); (iii) prime-to-`p` compact-open levels above level three in
the tower; (iv) the remaining fields of `Va3Lemma623SourceData`.

---

**Roadmap:** Revision 5.13, mathematical checkpoint 2026-09-10.
Sections below the horizontal rule are historical where they conflict with
this checkpoint.

## Closed this round: the finite-level tower, and Va3 6.2.3's field `A`

* `StandardModularLevelThreeComponentTower.tower` — an actual finite-level
  tower over the fixed integral fine level-three modular model, made of its
  connected-component (determinant) quotients `Spec O_(v)[zeta_3]` and
  `Spec O_(v)`; the transition is the actual finite etale surjective cyclotomic
  spectrum map and is not an isomorphism, so the tower is genuinely
  nonconstant.  Its ingredient
  `StandardModularIntegralLevelThree.zeta_cyclotomic` puts the primitive cube
  root of unity `zeta = B/(B + C)` in the level-three algebra over an arbitrary
  base ring.
* `M1Production.fixedModularBaseTower` — hence the tower is no longer a caller
  argument, and `fixedModularTransferData_baseTower_isNonconstant` discharges
  the anti-vacuity clause.
* `StandardModularVa3SourceExtensionData.modularVa3SourceExtensionData` — Va3
  6.2.3's healthy-base-change package `A` at the fixed modular boundary.
* A pre-existing whole-project build failure in
  `RequestProject/Vasiu/SmoothSourceExtensionData.lean` was repaired.

```text
K-IMP   complete (conditional implementation)
K-CERT  open
M0-T    open
M1      open

Va3Lemma623SourceData fields proved at modular indices: 4 / 17
Live M1 caller inputs at the fixed boundary: 3 (hEP, coverModel_proEtale,
  coverModel_isICM)
```

**Next items, in the frozen order.**  (i) Va3 6.1.2's two deep cover clauses at
the constructed normalization (`coverModel_proEtale`, `coverModel_isICM`);
(ii) prime-to-`p` compact-open levels above level three in the tower;
(iii) the remaining thirteen fields of `Va3Lemma623SourceData`.

---

**Roadmap:** Revision 5.12, mathematical checkpoint 2026-09-10.
Sections below the horizontal rule are historical where they conflict with
this checkpoint.

## Closed this round: the `SL2 -> PGL2` central isogeny, in full

The retained classical premise
`ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny` is now a
theorem, `ModularCurveSL2FaithfullyFlat.standardSL2AdjointCentralIsogeny`.
The one clause that was still open, faithful flatness of the coordinate map
`O(PGL2) -> O(SL2)`, is proved in two steps:

* `ModularCurveSL2AdjointInjective.coordRingHom_injective` — the coordinate map
  is injective (`SL2 -> PGL2` is schematically dominant).  Over the rank-two
  free extension `O(GL2)[s]/(s^2 - det^{-1})` the scaled matrix `s.g` has
  determinant one, hence defines a point factoring through `O(SL2)`, and the
  adjoint representation does not see the scalar `s`.
* `ModularCurveSL2FaithfullyFlat.coordRingHom_faithfullyFlat` — `O(SL2)` is a
  projective, hence flat, `O(PGL2)`-module, by the explicit dual basis coming
  from the `mu_2` parity projections of the sign involution `g |-> -g`
  (`ModularCurveSL2SignInvolution`) and the relation `ad - bc = 1`;
  faithfulness follows because the even-part coordinate function is an
  `O(PGL2)`-linear retraction sending `1` to `1`.  (`O(SL2)` is *not* free over
  `O(PGL2)`, so a basis argument is not available.)

**Production input removed.**  `standardDerivedCentralIsogeny` is gone from
every caller signature: `ModularCurveLiteralSemantics.correctedPreabelianTransferData`,
the whole cover-normalization chain in `StandardModularCoverNormalization`, and
the `M1Production` producers.  The live signature of the fixed-boundary
producer is now

```text
M1Production.fixedModularTransferData
  five_le_p, hEP, baseTower, coverModel_proEtale, coverModel_isICM
```

i.e. one narrow classical source theorem (the level-three extension property
[Va3, 3.2.3 3)], stated at the fixed morphism), the finite-level tower, and
Va3 6.1.2's two deep cover clauses at the internally constructed normalization.

```text
K-IMP   complete (conditional implementation)
K-CERT  open
M0-T    open
M1      open

HonestM1Witness anti-vacuity clauses: 12 / 14
Va3Lemma623SourceData fields proved at modular indices: 3 / 17
Live M1 caller inputs at the fixed boundary: 5 (five_le_p, hEP, baseTower,
  coverModel_proEtale, coverModel_isICM)
```

M1 remains a nonvacuity test on the modular adjoint type `A1`; it is not the
full `D_n^H` theorem, and no modular `Va3Lemma623SourceData` has been
constructed, so there is still no invocation of `actualTargetMSpine` on an
honest witness.

**Next items, in the frozen order.**  (i) Va3 6.1.2's two deep cover clauses at
the constructed normalization (`coverModel_proEtale`, `coverModel_isICM`);
(ii) an actual compact-open finite-level tower over the fixed level-three
model; (iii) the remaining fields of `Va3Lemma623SourceData`.

---

**Roadmap:** Revision 5.10, mathematical checkpoint 2026-09-06.


## Closed this round: three clauses of the `SL2 -> PGL2` classical premise

`ModularCurveToricTarget.kernelCoord_moduleFinite` proves that the
scheme-theoretic kernel of the constructed `SL2 -> PGL2` has coordinate algebra
finite over `Q` (the kernel is `mu_2` as a scheme), and
`ModularCurveSL2FiniteOverAdjoint.coordRingHom_finite` /
`coordRingHom_finitePresentation` prove that the morphism is finite and its
coordinate map of finite presentation.  By
`ModularCurveSL2FiniteOverAdjoint.centralIsogeny_of_faithfullyFlat` the retained
premise `SGA3StandardSL2AdjointCentralIsogeny` now follows from faithful
flatness of `O(PGL2) -> O(SL2)` alone; that single clause is the remaining
frontier item on this branch (see `TASK_STATE.md` for the intended route).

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
Va3Lemma623SourceData fields proved at modular indices: 3 / 17
Live M1 caller model arguments: 5 (was 10)
```

The three constructed fields are `E`, Va3's reflex-generated finite Galois
base, at the exact index `D.targetPrime.localRing`
(`M1Production.modularVa3ReflexGaloisBase`); `hrestrict`, the restriction
clause, proved in `StandardModularVa3SourceFields.hrestrict` from the fact
that the modular target reflex prime *is* the base reflex prime, so the
arithmetic base morphism is the spectrum of the canonical identification of
two equal local rings; and `hp2 : p ≠ 2`, derived from `5 ≤ p`.  All three are
wired into the focused producer
`StandardModularVa3SourceFields.modularVa3Lemma623SourceData`, exposed at the
production index as `M1Production.modularVa3SourceDataProducer`.  The
remaining fourteen fields are untouched.

**Caller signature reduction.**  `M1Production.modularTransferData` no longer
takes `coverModel`, `coverGenericToBaseModel`, `coverNormalization`,
`coverNormalization_over` or `coverNormalization_isNormalization`.  All five
are constructed in `StandardModularCoverNormalization`: the actual finite map
of Shimura quadruples `G₁ → G^ad` at the fixed modular reflex prime, Deligne
functoriality applied to it, the resulting generic-to-model morphism through
the base model's generic-fibre identification, and Mathlib's actual relative
normalization (Stacks 035H) of the base model in that generic object.  The
remaining model arguments are `baseModel`, `baseModel_isICM`, `baseTower`,
`coverModel_proEtale` and `coverModel_isICM`, the last two now stated at the
internally constructed normalization.

**Why the base model cannot follow.**
`StandardModularBaseModelObstruction.not_forall_exists_baseModel` proves that
no construction can produce, for *every* model-geometry boundary, an integral
canonical model at the modular index: over the boundary that interprets every
generic Shimura variety by the empty scheme there is none, since a faithfully
flat model has a nonempty generic fibre.  So `baseModel`/`baseModel_isICM`
(and with them the base tower and the two cover clauses, whose statements
refer to the generic Shimura variety) can only be removed after a boundary
whose generic Shimura varieties are *constructed* is fixed.  That is a
separate contract change, not a missing modular-curve theorem.

**Tower nonconstancy.**  `StandardModularNonconstantTower.tower_isNonconstant`
exhibits an actual `FiniteLevelTower` over the fixed modular integral base
whose nontrivial transition is the finite, étale, surjective spectrum map of
the integral cyclotomic extension and is *not* an isomorphism.  This shows the
nonconstancy clause is satisfiable by actual schemes; it is not the
production's `baseTower`, whose model is caller-selected.

## Closed Edges

**Va3 6.2.3's component comparison `C` is constructed at the exact production
index.**  `M1Production.modularVa3GenericComponentComparison` inhabits
`Va3GenericComponentComparison` at `M1Production.modularTransferData`, with the
already proved reflex-generated trivial Galois base `E` and the already proved
actual `K₀ = Frac(W(𝔽̄_p))` as comparison base.  It is a direct application of
`ofGeometricallyConnectedOfIsIso`; no new sufficient-condition structure was
introduced.  Three inputs remain, and all three are about the caller-selected
`ModelGeometryBoundary`: a represented connected component of
`D.targetGenericShimuraVariety.carrier`, its geometric connectedness over the
generic base, and `IsIso E.genericComparisonOverExtension`.  Because the
producer is not argument-free, **no source field count changes**: it is still
3 / 17.

**Why that is a contract frontier, proved.**
`StandardModularComponentComparisonObstruction.exists_boundary_without_generic_components`
and `not_forall_exists_component`: over the already constructed
`emptyGenericBoundary` no index admits a represented connected component at
all, so `targetComponentOverBase` cannot be a function of `B`.  Removing `B`
from the modular production path requires changing the transfer carrier itself
— `ModelGeometryBoundary` demands both a generic Shimura variety at *every*
index and functoriality for *every* finite quadruple map, so overriding the
finitely many production indices inside an arbitrary boundary does not
typecheck.  That carrier specialization is the exact next step.

**`SL₂ → PGL₂` kernel is `μ₂` on points.**
`ModularCurveToricTarget.mem_kernel_points_iff_mu2` (in
`RequestProject/Vasiu/ModularCurveSL2KernelMu2.lean`): for every commutative
`ℚ`-algebra `A`, an `SL₂`-point is in the kernel iff its matrix is `a·1` with
`a² = 1`.  `centralIsogeny_of_kernel_finite` no longer takes a `Module.Flat ℚ`
argument (automatic over a field), so the retained classical premise reduces to
two facts: the *scheme-theoretic* `ℚ[a]/(a²-1)` presentation of the kernel
(giving `Module.Finite ℚ`) and fppf surjectivity of `O(PGL₂) → O(SL₂)`.

**Va3 6.2.3's component clause now holds at Va3's own comparison base.**
`StandardModularVa3K0ComponentConnectedness` specializes the componentwise
geometric-connectedness theorem for the split fine level-three base to
`K0 = Frac(W(F-bar_p))`, using the primitive cube root of unity already
constructed there for `p != 3`; `not_preconnectedSpace_base_K0` records that
this base really does split, so the clause must be componentwise.  This closes
the "geometric connectedness of the actual modular components over the
comparison base" input; the *comparison* field of
`Va3GenericComponentComparison`, and the identification of the abstract cover
with the fixed modular scheme, are unaffected and still open.


**Specification defect found and repaired (base conflation in `C`).**
`Va3GenericComponentComparison` used to ask for geometric connectedness of the
selected cover component over the fraction field of the *reflex-generated*
Galois base `E`.  Va3 6.2.3 asks for it over `K0 = W(F)[1/p]`, a different
base: `E_(p)` is generated by the source reflex field over the target reflex
field and by nothing else, whereas `K0` is the geometric comparison base.  In
the modular specialization all reflex fields are `Q`, so the old clause was
strictly stronger than the source and unfillable, while the component-splitting
field `Q(zeta_3)` must not be substituted for `E`.  The contract now carries
`Va3GeometricComparisonBase` and states the clause at `K0`, exactly as in the
source; the `E`-level component identification is kept, is documented as the
project-level datum along which the descent datum is transported, and is proved
to imply Va3's own `K0`-level identification
(`Va3GenericComponentComparison.comparisonOverK0`).  With that distinction
restored, the reflex-generated `E` at the modular indices is the identity
cover and is now constructed
(`StandardModularVa3ReflexGaloisBase`, `M1Production.modularVa3ReflexGaloisBase`).
This is `E` only: no `C` is asserted, and no claim is made that the identity
base splits any connected component.

**Va3's `K0` is now constructed as a field** in
`StandardModularVa3ComparisonBase`: `Frac(W(F-bar_p))` has characteristic
zero, contains a primitive cube root of unity for p != 3, receives the fine
level-three component field `Q[X]/(X^2+X+1)`, and receives the modular
reflex-prime local ring.

**It is now an actual `Va3GeometricComparisonBase`.**  The recorded blocking
defect (`IsFractionRing O (Frac O)` at `O = (basePrime p hp).localRing`) is
resolved by `StandardModularVa3GeometricBase.fractionRingLift`: the
fraction-field extension of an injective map of a domain into a field is
constructed once, generically, where the tautological localization structure
is the one instance search finds, and the resulting bare ring homomorphism
specializes to the reflex-prime carrier with no diamond.  `K0` is therefore
installed as `modularComparisonBase` at the fixed modular reflex prime, as
`targetComparisonBase` at the exact index `D.targetPrime.localRing`, and as
`M1Production.modularVa3GeometricComparisonBase` at the exact production
transfer datum.  This is the `comparisonBase` field of
`Va3GenericComponentComparison`, not a whole `C`; the counts are unchanged.

**Negative regression installed.**
`Va3ComponentSplittingRegression.not_connected_selfBaseChange`: `Spec Q(zeta_3)`
is connected but `Spec (Q(zeta_3) tensor_Q Q(zeta_3))` is not.  "A connected
component over the base remains one connected component after an arbitrary
splitting extension" is therefore not a theorem and must not be demanded of
any base; Va3 supplies geometric connectedness separately, at `K0`.

**Fixed modular generic scheme (first step).**
`StandardModularLevelThreeGenericScheme` proves that complex points of an
affine `Q`-scheme over `Spec Q` are exactly its `Q`-algebra maps into `C`,
uses that to upgrade the proved point-valued period equivalence to an actual
`ComplexUniformization` of the *fixed* fine level-three scheme at the exact
index `H_p K^p(3)`, and puts that fixed scheme over
`ICMGeometry.genericBase (basePrime p hp).localRing`, yielding
`fixedGenericShimuraVariety` whose only argument is the arithmetic base's
healthy-regular test class.  The production transfer datum still consumes
`ModelGeometryBoundary.genericShimuraVariety`; no caller input disappeared and
no new generic-scheme boundary was introduced.

**`SL2 -> PGL2`.**  Kernel centrality is proved
(`ModularCurveToricTarget.standardCoverDerivedToAdjoint_kernel_isCentral`);
`centralIsogeny_of_kernel_finite` now isolates the two remaining classical
facts (kernel coordinate algebra finite over `Q`, i.e. the scheme-theoretic
kernel is `mu_2`, and fppf surjectivity of `O(PGL2) -> O(SL2)`); flatness is
no longer an argument because it is automatic over a field, and the kernel is
proved to be `mu_2` on algebra-valued points in
`ModularCurveSL2KernelMu2.mem_kernel_points_iff_mu2`.  The retained premise
`SGA3StandardSL2AdjointCentralIsogeny` is otherwise unchanged.

**Current priority override:** work toward the actual Va3 source fields.
The actual modular reflex-prime maps are proved to be equivalences in
`StandardModularVa3Arithmetic`.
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
The local decomposition `K tensor[Q] Q_v = prod_{w | v} K_w` at the actual
finite index of Gaussian primes above `v` is proved and bijective
(`ModularCurveCMGaussianLocalDecomposition`): density is
`ModularCurveCMGaussianWeakApproximation.diagonal_dense_above`, and
`External/FLT/AdicWeakApproximation` supplies integral approximation, the
Chinese-remainder simultaneous approximation, and common-denominator reduction
for arbitrary completed targets.

The finite-adelic comparison itself is now constructed.
`External/FLT/FiniteAdeleBaseChange` proves functoriality of the finite adele
ring along an integral extension of Dedekind domains: the contraction map
`below` on height-one spectra with finite fibres, the induced ring homomorphism
`mapAdeles`, its coordinate formula at a place over a prescribed place,
compatibility with the two diagonals, evaluation at a single place (surjective),
and continuity for the restricted-product topologies.
`ModularCurveCMFiniteAdeleComparison` specializes this to `Z -> GaussianInt`,
`Q -> K`, constructs the K-algebra comparison
`tensorMap : K tensor[Q] A_{Q,f} -> A_{K,f}`, proves that its block above every
rational prime is exactly the local decomposition map precomposed with
evaluation at that prime, that each such block is surjective, and that
`tensorMap` is injective.

What is still missing for the identification with the finite ideles is global
surjectivity, i.e. the integral statement `O_K tensor[Z] Z_v = prod_{w | v} O_w`
at almost every rational prime.  No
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
