# Changelog

## 2026-09-28 — Iteration 4 closed (T2b step 2, build time)

* `Va3AmbientIntegralData` (in `Conditional/Va3ComponentNormalization`): the ambient input of the
  Va3 6.2.3 chain — integral action with generic restriction, and uniqueness of maps into
  `M_{O_(v₂)}`.  Constructors `ofFiniteLevelEP` (old derivation, producers), `ofIsSeparated`;
  `hom_ext_of_isSeparated` (in `Va3ComponentKernelInvariance`).
* `Va3Lemma623SourceData`: field `J` replaces `hrestrict`, `hEP`; every chain declaration takes
  `J` instead of the pair.
* `ambientModel_isICM` removed; `Va3Remark3215CompactLevelOpenClosed` loses its unused ambient
  ICM index.
* Actual production: `va3AmbientData`, and `va3AmbientICM` for the conditional Remark 3.2.15
  derivation.  Removed the dead `transferData_coverEP`,
  `fixedModularTransferData_coverEP`, `heckeModularTransferData_coverEP`.
* Build time: `CorrectedPreabelianTransferSourceData` split into a six-module chain;
  `componentSemilinearMap_mul` and `descendedTargetGenericComparison_toAmbient` kernel hotspots
  fixed.

## 2026-09-27 — Iteration 4 after T2a (premature close note; superseded by the entry above)

* `Conditional/AllLevelHeckeSource`: `AllLevelHeckeSource` (all-level object, EP, generic
  action, level quotient); integral action derived from all-level EP; normalizer descent
  `IsFiniteLevelQuotient.normalizerAction`; `finiteAction` on the finite model without
  finite-level EP.

## 2026-09-27 — Iteration 4 (T2a, T2b step 1)

* `Conditional/AllLevelHeckeSource`: all-level object with genuine action; normalizer descent.
* `CorrectedPreabelianTransferData.coverAllLevel` (+ healthy, integral); the Va3 6.2.3 source
  model is the base change of `𝓜₁`; `SourceExtensionData.sourceEP` derived, field removed.
* Component smoothness is the explicit field `Va3SourceIntegralComponent.sourceComponent_smooth`.

## 2026-09-26 — Iteration 4 (T1): `CorrectedPreabelianTransferData` retyped

* The old finite-level ICM fields are replaced by generic isomorphisms (data), finite-level
  smoothness, and the all-level extension property of the base; the cover's all-level EP is
  `TransferCoverFromBase.coverModel_isFiniteLevelOfICM`.
* The old finite-level EP is now explicit (`BaseFiniteLevelEP`/`CoverFiniteLevelEP`); the Va3
  6.2.3 component step carries it as `Va3Lemma623SourceData.hEP`.  See `docs/ITERATION_04_LOG.md`.

## 2026-09-26 — Iteration 3: the uniform trisection step and `Y(27) → Y(9)`

* `Vasiu/StandardModularIntegralLevelNineScheme`: the level-nine scheme over integral `Y(3)`.
* `Foundations/PolyNormalForm`, `Foundations/TripleFormulaChecks`, `Foundations/TripleFormula`:
  kernel-reflected polynomial identities; multiplication by three on `y² + a₁xy + a₃y = x³`.
* `Vasiu/UniformTrisection{Data,IsogenyChecks,SlopeCheck,Generic}`, `Vasiu/UniformTrisection`:
  `3 • P' = R` over a field for any affine `R` with `y_R ≠ 0` and `R` not 2-torsion, factored
  through the 3-isogeny with kernel `⟨(0,0)⟩`.
* `Vasiu/UniformTrisectionStep`: the trisection algebra `B[u]/(u³ − Y_R)[v]/(v³ − rad)` is
  finite, free, étale and surjective, with fibrewise `3P' = R`; `Tri2` for a basis.
* `Foundations/IndependenceLift`: independence of order `3ᵏ` lifts through trisection.
* `Vasiu/StandardModularIntegralLevelTwentySeven{,Fibre}`: `Y(27) → Y(9)` finite étale;
  with a fibrewise level-27 structure (`fibre_levelTwentySeven`); `Tri`/`Tri2` made opaque with an
  explicit instance layer.
* `Vasiu/UniformTrisectionTower`, `Vasiu/StandardModularIntegralTower`: the recursive tower
  `Y(3ⁿ⁺²)` over `Y(9)`; each step finite étale; fibrewise independence of order `3ⁿ⁺²`.
* Terminology: "fibrewise modular interpretation" in place of "generic interpretation".
* `docs/ITERATION_03_LOG.md`. Gates: 0 / 17 unchanged.

## 2026-09-25 — Iteration 2: `Y(9) → Y(3)` end to end

* `Vasiu/StandardModularIntegralLevelNine`: explicit level-nine cover of integral `Y(3)` —
  étale, finite, free, surjective on spectra; universal marking; level-nine structure in every
  field fibre; realisation of all lifts over algebraically closed points.
* `Foundations/KummerNormalForm` (kernel-checked normal-form arithmetic),
  `Foundations/CubeRootExtension`, `Vasiu/StandardModularLevelNine{Data,ChecksP,ChecksQ,
  Fibre,Structure}`, `Vasiu/StandardModularIntegralUniversalCurve`; generators in
  `scripts/level_nine/`.
* Earlier in the iteration: `Foundations/CodimOneExtension`,
  `Conditional/Va3ComponentKernelInvariance`.
* Corrections: the `Y(3)` domain claim; the `FiniteLevelOfICM` finite-type docstring.
* `docs/ITERATION_02_LOG.md`: results, limits, revised estimate. Gates: 0 / 17 unchanged.

## 2026-09-24 — Iteration 1 review

`docs/ITERATION_01_REVIEW_2026-09-24.md`: iteration 1 measured (11 commits, 19 new modules,
about 3,200 Lean lines); mathematical gaps (Va3 3.2.3.1 6) descent false — S1; missing
quasi-projectivity hypothesis in the proof of Va3 6.2.3 — S2; this repository's finite-level
extension-property errors); estimate of remaining iterations by milestone.

## 2026-09-24 (third round) — The extension property ascends to relative normalizations

* `Conditional/NormalizationLifting`: lifting through relative normalization; smooth schemes
  over an integrally closed domain are integrally closed in their generic fibre;
  `NormalizationLiftsHealthyRegular` proved for generically normal test classes;
  [Va3, 3.2.3.1 5)] as `hasExtensionProperty_of_isNormalizationOfIn`.
* `Conditional/NormalizationAllLevelCover`, `Conditional/AllLevelCoverBaseChange`: the
  corrected clause ascends to normalizations and survives change of arithmetic base.
* `Conditional/TransferCoverFromBase`, `Conditional/TransferTargetFromBase`: cover and target
  corrected clauses from the base's; `Va3Lemma623SourceFaithfulTransferTheorem.ofGeometry`.
* `Vasiu/StandardModularCoverFromBase`, `Vasiu/StandardModularTargetFromCarrier`: the modular
  boundary is generically normal; the carrier supplies the extension-property content of the
  corrected modular transfer.

## 2026-09-24 (second round) — The pro-étale clause is a theorem; K-CERT residual down to nine clauses

Ledger in `TASK_STATE.md` ("Second round").

* `Conditional/ThinLimitFlatness`: limits of thin cofiltered diagrams of affine schemes
  are flat over each stage; a finite étale tower with affine transitions has flat limit
  projections and a flat limit (`FiniteEtaleTower.limit_hom_flat_of_affineHom`).
* `Conditional/LevelProjectionProEtale`: `FiniteLevel.flat_proj`, `surjective_proj`,
  `isVasiuProEtaleCover_proj`, `isVasiuProEtaleCover_proj_of_le`: the pro-étale clause of
  [Va3, 3.2.3 2)] follows from the limit clause and the finite étale tower.
* Carrier fields removed (now theorems of the same name): `ModularPrimeToPICM`
  (`isProEtaleAtBaseLevelData` → `isProEtaleAtBaseLevel'`, `model_flat`),
  `ActualModularPrimeToPSource` (`isProEtaleAtBaseLevel`, `model_flat`),
  `ActualModularPrimeToPTowerSource` (`isProEtaleAtBaseLevel`).
* `StandardModularAllLevelCover`: `fineLevelAllLevelCover` and
  `productionBaseModel_isFiniteLevelOfICM` — the corrected ambient clause of the modular
  production without the finite-level extension property `hep`.
* Labels: N01, N02, N03, N09 (abstract/propositional statements say what they are),
  N07/N12 (Faltings citations point to the corrected proof, purity paper Prop. 4.1),
  N13 (superseded frontier headings), N14 (layout counts and endpoint).

## 2026-09-24 — Audit tiers A–D: Tier A merged, corrected targets, affine limits faithfully flat

Response to `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`; ledger in `TASK_STATE.md`.

* **Tier A.** The external Tier A archive was merged where it compiles at pinned
  `v4.28.0` and is in scope (stale `GateTests` docstrings, smooth-class EP relabels,
  `smoothTestClass_isFlatReduced`); edits written for a newer Mathlib and the
  out-of-scope import narrowing were not merged. Completed: all remaining relabels and
  stale report references; transition surjectivity derived from the quotient
  projections instead of connectedness (`surjective_transition_of_surjective_proj`,
  `isSmoothLevelTower_of_proEtale`, `FiniteEtaleTower.ofSurjectiveCone`); README and
  status corrections.
* **Tier B.** `AllLevelCoverWithEP`, `IsSmoothIntegralModel`, `IsFiniteLevelModel`,
  `IsFiniteLevelOfICM`: the extension property on the all-level object, as in
  [Va3, 3.2.3]. `TargetMConclusionSourceFaithful`, `Va3Lemma623SourceFaithfulTransferTheorem`,
  `gst_8_2_4_preabelian_transfer_sourceFaithful`; the old statements imply the new.
  `hasExtensionProperty_of_section`: the true (split) case of Va3 3.2.3.1 6) descent.
  `baseLevelAllLevelCover`: the modular carrier supplies the corrected predicate at `H₀`.
* **Tier C.** `Module.Flat.of_directedSystem`, `Module.FaithfullyFlat.of_directedSystem`;
  `FiniteEtaleTower.limit_hom_flat`, `limit_hom_surjective`: the limit of an affine
  étale tower is faithfully flat. `realizationBelow` no longer takes `hsurj`/`hflat`.
* **Tier D.** `IsExtensiblePair`, `HasExtensiblePairExtensionProperty`,
  `Va3ExtensiblePairDescent` ([Va3, 3.2.1 1), 3.2.3.2 a)]); uniqueness is automatic
  (`hasExtensiblePairExtensionProperty_of_exists`).

## 2026-09-20 — K-CERT rescue round: represented tower, actual inverse limit, faithful flatness as a theorem

Full account: `K_CERT_RESCUE_ROUND_REPORT.md`; donor audit: `K_CERT_DONOR_AUDIT.md`.
New modules `RequestProject/External/FLT/LevelModuliPackage.lean`,
`RequestProject/Concrete/LevelModuliTower.lean`,
`RequestProject/Conditional/CofinalLevelLimit.lean`,
`RequestProject/Vasiu/StandardModularActualPrimeToPTower.lean`; no existing
module was modified.

* The pinned FLT donor's level-moduli representability core
  (`LevelModuliDatum`, `LevelModuliPackageAbs`) is ported; every other donor
  closure inspected is rejected on measured size and toolchain drift.
* `LevelModuli.PrincipalLevelTower`: the represented finite levels, their
  level-forgetting transition morphisms over `Spec A` with identity and
  composition laws, and the **actual inverse limit** `Spec (colim_i B₀ i)` with
  the projective-limit universal property `existsUnique_lift`.
* `FiniteLevelSystem.isLimitOfLevels_of_cofinal`: the projective-limit clause on
  a cofinal family of levels gives the clause on all compact open levels;
  `isLimitOfLevels_of_principal` is the modular instance, conditional on the
  isolated statement `PrincipalLevelsCofinal`.
* `ActualModularPrimeToPTowerSource.model_flat` and `.model_surjective`: the
  faithful flatness of [Va3, 3.2.3 1)] is now a **theorem** of the other
  clauses, so the K-CERT residual drops from twelve clauses to ten
  (`actualModularPrimeToPICM_ofTower`).

## 2026-09-20 — K-CERT: the actual modular prime-to-`p` carrier

Full account: `K_CERT_ROUND_REPORT.md`; field audit: `K_CERT_PART_A_FIELD_AUDIT.md`.
New modules `RequestProject/Vasiu/StandardModularPrimeToPCompactOpenLevels.lean`,
`RequestProject/Vasiu/StandardModularActualPrimeToPCarrier.lean`,
`RequestProject/Vasiu/StandardModularActualPrimeToPProduction.lean`; no existing
module was modified.

* [Va3, §2.1] for `G^ad(𝔸_f^p)` is three theorems, not three caller fields.
* The base, level-three and finer levels of the production are the actual
  principal prime-to-`p` levels `K(3)^p ⊇ K(N)^p`, with the actual inclusion.
* `actualModularPrimeToPICM` exposes the remaining twelve clauses of
  [Va3, 3.2.3 1), 2), 3)] individually; `targetMConclusion_ofActualModularSource`
  is the live M1 endpoint and has no `ModularPrimeToPICM` argument.
* `levelThree_proj_not_isIso`: no `ModularPrimeToPICM` is a finite-level
  truncation — the projection `𝓜 ⟶ 𝓜/H^p(3)` is never an isomorphism.

## 2026-09-20 — `Va3WiringInputs` deleted; the retained ambient clause reduced to two source items

Full account: `VA3_WIRING_BUNDLE_DELETION_ROUND_REPORT.md`.

* `RequestProject/Vasiu/StandardModularActualProduction.lean`: new field
  `ActualModularProductionInput.baseModel_quasiCompact` ([Va3, 3.2.3 2)]),
  replacing the last field `hqcBase` of the caller bundle.
* `RequestProject/Vasiu/StandardModularActualProductionIndex.lean`: the
  structure `Va3WiringInputs` and its namespace are **deleted**; `va3K`,
  `hqc`, `va3Q`, `va3R`, `va3P`, `va3R_proj_isIso`, `va3T`, `va3F` are now
  members of `ActualModularProductionInput`.
* `Va3CorrectedHeckeInputs` and `Va3FullHeckeInputs` are indexed by the
  production datum directly; all downstream modules follow.
* `ofPrimeToP_baseModel_quasiCompact`, `ofPrimeToPFull_baseModel_quasiCompact`
  replace `va3WiringInputsDerived` / `va3WiringInputsFull`: over the strong
  prime-to-`p` carrier the clause is a theorem at the finite level and at the
  full object.
* New `RequestProject/Vasiu/StandardModularVa3PrimeToPResidualClause.lean`:
  `productionBaseModel_surjective`,
  `baseModel_isICM_of_genericIso_of_extensionProperty`,
  `honestM1WitnessCorrectedResidual`, `targetMConclusion_ofPrimeToPResidual` —
  the retained ambient clause is reduced to the generic identification
  [Va3, 3.2.3 1)] and the extension property [Va3, 3.2.3 3)] of the
  production's finite level, everything else being a theorem of the carrier.

## 2026-09-19 — Va3 6.2.3's field `K` deconditioned; the quasi-compactness clause reduced to the ambient model

Full account: `VA3_HPROJ_AMBIENT_QC_ROUND_REPORT.md`.

* `RequestProject/Vasiu/StandardModularActualProductionIndex.lean`: imports
  `StandardModularActualProductionProjection`, deletes the wiring field
  `hproj`, and builds Va3 6.2.3's field `K` from the theorem
  `va3WiringInputs_hproj`.
* New `RequestProject/Vasiu/StandardModularVa3AmbientQuasiCompact.lean`:
  `quasiCompact_descendedToAmbient`, `quasiCompact_baseModelOverTargetPrime`,
  `quasiCompact_descendedComponent_of_baseModel` — Va3 6.2.3's
  quasi-compactness clause for `𝒞_p` follows from quasi-compactness of the
  ambient model `𝓜 ⟶ Spec O_(v)`.
* New `RequestProject/Vasiu/StandardModularVa3DescendedQuasiCompact.lean`: the
  converses and the equivalences `quasiCompact_descendedComponent_iff`,
  `quasiCompact_descendedComponent_iff_baseModel`.
* `Va3WiringInputs` now has only `hqcBase` (quasi-compactness of `𝓜`) and
  `baseAction`; `Va3WiringInputs.hqc` survives as a derived theorem.
* `Va3CorrectedHeckeInputs` and `Va3FullHeckeInputs` lost the fields `htopFull`,
  `hlcFull`, `htdFull` of [Va3, §2.1]: all three are theorems about the full
  ambient group `G₂(𝔸_f)`.

## 2026-09-17 (third round) — Va3 6.2.3's field `V` (Remark 3.2.15) is a theorem

Full account: `VA3_FIELD_V_REMARK3215_ROUND_REPORT.md`.

* New `RequestProject/Conditional/Va3Remark3215FromExtensionProperty.lean`:
  Va3 Remark 3.2.15 as a general theorem — a morphism between two integral
  canonical models whose generic fibre is an open and a closed immersion is
  itself an open and a closed immersion.  Inputs: the field `N`, generic-fibre
  density, and the extension property of both models.  Also
  `mem_range_genericFibreMap_of_mem_range` (a point of a generic fibre lifts
  through a morphism of models whenever its image does).
* New `RequestProject/Conditional/Va3Remark3215CompactLevelDerived.lean`:
  `va3Remark3215CompactLevelOpenClosed_of_icm` — the field `V` of
  `Va3Lemma623SourceData`, derived at every index from `G`, `N`, the two
  integral-canonical-model witnesses and `A`.
* New `RequestProject/Conditional/Va3CompactQuotientRealizationIndependence.lean`:
  the remaining caller clauses `T` and `F` depend only on the compact open
  level, transporting along the comparison isomorphism of any two realizations
  of `𝒞_p/𝒽₀`.
* `RequestProject/Vasiu/StandardModularVa3CorrectedProducer.lean`: new
  `va3VCorrected` and `va3SourceDataProducerCorrectedWithV` — **fifteen of the
  seventeen** fields of Va3 6.2.3 internal at the corrected compact open
  subgroup; caller fields are now only `T` and `F`.

## 2026-09-17 (second round) — Va3 6.2.3's fields `H`, `R`, `P`, `G` rebuilt at the corrected compact open subgroup `H₀⁺`

Full account: `VA3_CORRECTED_LEVEL_HRPG_ROUND_REPORT.md`.

* New `RequestProject/Vasiu/StandardModularVa3CorrectedHeckeStabilizer.lean`:
  the field `H` over the unchanged full ambient group `G₂(𝔸_f)` with
  `𝒽₀ = H₀⁺ = ⟨K(3), δ⟩`; the deck lift in `𝒽₀` acts nontrivially on the
  selected component and on `𝒞_p`.
* New `RequestProject/Vasiu/StandardModularVa3CorrectedCompactQuotient.lean`:
  the field `R` as the two-stage quotient of [Va3, §3.4.5]
  `𝒞_p ⟶ 𝒞_p/K(3) ⟶ (𝒞_p/K(3))/(H₀⁺/K(3))`, not `quotientOfTrivialAction`;
  the projection is provably not invertible.
* New `RequestProject/Vasiu/StandardModularVa3CorrectedFiniteAdelicMap.lean`:
  the field `P` with the full homomorphism `G₂(𝔸_f) ⟶ G^{ad}(𝔸_f)` and the
  explicit finite-level requirement `image(H₀⁺) ≤ ambient finite level`.
* New `RequestProject/Vasiu/StandardModularVa3CorrectedGenericEmbedding.lean`:
  the field `G` (Va3 3.2.14 at the corrected compact level) and the proof that
  the former degree-two obstruction no longer applies.
* New `RequestProject/Conditional/FiniteLevelTwoStageQuotient.lean` and
  `RequestProject/Vasiu/StandardModularVa3CorrectedFullCarrierBridge.lean`:
  two-stage quotient theory and the corrected quotient inside the full
  prime-to-`p` tower of `ModularPrimeToPICM`.
* New `RequestProject/Vasiu/StandardModularVa3CorrectedProducer.lean`:
  `va3SourceDataProducerCorrected`, 14 of the 17 source fields internal.
* The principal-level implementations are retained unchanged as regressions.


## 2026-09-17 — the corrected compact level as an actual quotient; the residue of field `G`

Full account: `VA3_CORRECTED_LEVEL_QUOTIENT_ROUND_REPORT.md`.

* New `RequestProject/Conditional/FiniteLevelQuotientFactorization.lean`:
  [Va3, §3.4.5] as a transport principle for the finite-level quotient
  universal property (`IsFiniteLevelQuotient.of_factorization` and its
  converse, plus the packaged `FiniteLevelQuotient.ofFactorization`).
* New `RequestProject/Vasiu/StandardModularCorrectedCompactQuotient.lean`: the
  integral order-two deck quotient of the level-three model is an actual
  finite-level quotient by the corrected compact open subgroup
  `H₀⁺ = ⟨K(3), δ⟩`, and it is genuinely nontrivial (over `ℚ` its projection is
  the degree-two cover-to-adjoint morphism).
* New `RequestProject/Vasiu/StandardModularCorrectedQuotientEtale.lean`: that
  quotient projection is finite étale and a Vasiu pro-étale cover, the missing
  finite-presentation hypothesis being supplied by the Artin–Tate lemma.
* New `RequestProject/Conditional/Va3CompactLevelSingletonEmbedding.lean` and
  `RequestProject/Vasiu/StandardModularVa3FullGenericEmbeddingSingleton.lean`:
  Va3 6.2.3's field `G` from a single Hecke translate, the translate index
  being a subsingleton whenever the target generic Shimura variety is
  connected.
* No `sorry`, no custom axioms; the new endpoints use only `propext`,
  `Classical.choice`, `Quot.sound`.

## 2026-09-15 — the Jacobian criterion; Va3 6.2.3's field `N` is unconditional

Full account: `VA3_FIELD_N_JACOBIAN_ROUND_REPORT.md`.

* New `RequestProject/Foundations/JacobianIndependence.lean`: a derivation maps
  `I ^ 2` into `I`, and the Jacobian independence criterion `jacobian_no_relation`
  at an arbitrary prime (no rational point is needed).
* New `RequestProject/Foundations/RegularQuotientIndependent.lean`: the quotient
  of a regular local ring by finitely many sequentially independent elements is
  a regular local ring.
* New `RequestProject/Foundations/StandardSmoothRegular.lean`: a polynomial ring
  in finitely many variables over a field is regular; **a standard smooth algebra
  over a field is a regular ring**; hence
  **`SmoothFieldFiberRegularStalksInput` is a theorem**.
* New `RequestProject/Verified/SmoothRegularStalksUnconditional.lean`: the
  unconditional forms — smooth over a discrete valuation ring ⇒ regular local
  rings, regular (hence domain) stalks of a smooth `O`-scheme, and
  **Va3 6.2.3's field `N` for the smooth test class with no hypothesis**.
* New `RequestProject/Foundations/SmoothOverRegularBase.lean`: the general form
  **smooth over a regular ring ⇒ regular local rings** (and its global version),
  which the field case makes possible — the one-dimensional case split of the
  previous round is replaced by localization of the base at the contracted prime.
* The library builds with no `sorry`, no `admit` and no custom axioms; the new
  endpoints use only `propext`, `Classical.choice`, `Quot.sound`.

## 2026-09-14 (later round) — smooth over a DVR ⇒ regular local rings; field `N` inputs

Full account: `VA3_FIELD_N_SMOOTH_STALKS_ROUND_REPORT.md`.

* Repaired the build: `RequestProject/Foundations/RegularLocalCut.lean` (two
  elaboration errors) and
  `RequestProject/External/FLT/SmoothRegular/EtaleLocalization.lean` (a
  deterministic timeout in a `defeq` search, removed by explicit arguments).
  The whole library builds again, `sorry`-free and axiom-clean.
* New `RequestProject/Foundations/LocalizationQuotientAtPrime.lean`:
  `A_p ⧸ I·A_p ≃+* (A ⧸ I)_{p/I}`.
* New `RequestProject/Foundations/SmoothGenericFibreRegular.lean`: the
  generic-fibre case of regularity for smooth algebras over a discrete valuation
  ring.
* New `RequestProject/Foundations/SmoothOverDVRRegularStalks.lean`: smoothness of
  the special fibre over the residue field, the special-fibre case of regularity,
  and **every local ring of a smooth algebra over a discrete valuation ring is
  regular**.
* New `RequestProject/Conditional/Va3SmoothStalksRegular.lean`: the scheme-level
  form (regular, hence domain, stalks of a smooth `O`-scheme) and **Va3 6.2.3's
  field `N` for the smooth test class with the smooth-over-a-field regularity
  input as its only hypothesis**.

## 2026-09-13 — Va3 6.2.3's field `N` (normal-flat generic-clopen extension)

Full account: `VA3_FIELD_N_ROUND_REPORT.md`.

* New `RequestProject/Foundations/NormalSchemeComponents.lean`: a locally
  noetherian scheme whose stalks are domains (the form in which normality is
  used) has clopen, pairwise disjoint irreducible components, equal to its
  connected components, each of which is an **integral** open subscheme — the
  "normal locally noetherian scheme = disjoint union of integral schemes"
  infrastructure the frontier recorded as missing.
* New `RequestProject/Foundations/GenericClopenGrouping.lean`: grouping of those
  components along a morphism from a dense open part to a coproduct of schemes;
  each component receives a well-defined summand index and the resulting opens
  form a pairwise disjoint open cover over which the morphism decomposes.
* New `RequestProject/Conditional/Va3NormalFlatClopenExtensionFromInputs.lean`:
  `normalFlatGenericClopenExtension_of_inputs` **proves Va3 6.2.3's field `N`**
  from four separated source-level inputs;
  `genericInclusion_isOpenImmersion` discharges the first over a discrete
  valuation ring; `normalFlatGenericClopenExtension_smoothTestClass` discharges
  three of the four for the smooth test class, leaving only domain stalks
  (regularity) and density of the generic fibre (flatness).
* New `RequestProject/Foundations/FlatGenericDensity.lean`: the affine core of
  that last input — for a flat algebra over a base ring, the locus where a
  nonzerodivisor of the base is invertible is dense in the spectrum.

## 2026-09-13 — Va3 6.2.3 fields `K` and `Q` at the corrected modular production

New module `RequestProject/Vasiu/StandardModularVa3BaseChangeCompatibility.lean`:

* `Va3SourceIntegralComponent.genericSemilinearMap_one` — clause 1 of the
  base-change compatibility at the identity Galois element, for an arbitrary
  transfer datum, Galois base and selected component.
* `Va3SourceIntegralComponent.genericSemilinearMap_eq_of_subsingleton` — that
  clause in full for a trivial Galois group (the modular case).
* `Va3SourceIntegralComponent.targetAmbientMap_struct` — the arithmetic-base
  coordinate of clause 2, proved unconditionally.
* `Va3SourceIntegralComponent.targetAmbientMap_eq_of_proj` and
  `baseChangeCompatibility_of_subsingleton_of_proj` — the field `K` from the
  single remaining `𝓜`-coordinate naturality equation.
* `trivialGaloisBase_effectiveDescent` — the field `Q` (effective Galois
  descent) over the trivial reflex-generated Galois base.
* `…ActualModularProductionInput.va3BaseChangeCompatibilityK` and
  `…va3EffectiveGaloisComponentDescentQ` — both fields at the corrected modular
  production datum.

All new endpoints depend only on `propext`, `Classical.choice`, `Quot.sound`.
Full account: `VA3_FIELD_K_Q_ROUND_REPORT.md`.

# Va3 6.1.2 and 6.2.3 at the actual generic objects (2026-09-13, later round)

Round target: the item recorded as next in `CURRENT_FRONTIER.md` — Va3 6.1.2 for
the actual pro-etale normalization, and the fields `C`, `I` over
`actualModularBoundary`.  Full account: `ACTUAL_BOUNDARY_VA3_ROUND_REPORT.md`.

- **New module** `RequestProject/Vasiu/StandardModularActualCoverNormalization.lean`.
  `CoverModelPresentation` (a smooth cover model with an actual *integral*
  morphism to the base model, no invertibility);
  `toBase_isNormalization` — that morphism **is** Va3 6.1.2's relative
  normalization, by smoothness plus transitivity of normalization;
  `exists_iso_coverNormalizationModel`;
  `coverNormalizationMorphism_isVasiuProEtaleCover` (clause (i)) and
  `coverNormalizationModel_isICM` (clause (ii)), also stated at
  `actualModularBoundary`; `identityPresentation`, which recovers the earlier
  index-blind situation as the case of an invertible normalization morphism.

- **Refactor** of `RequestProject/Vasiu/StandardModularVa3GenericBoundaryComponent.lean`.
  `ModularGenericPresentation` is now index-aware (`W`, `wq`, `connectedW`, `k0`
  indexed by `boundary.Datum`), and the blanket field `functoriality_isIso`,
  which the actual adjoint quotient refutes, is replaced by the explicit
  hypothesis `hfunct : IsIso D.targetToCoverGenericFunctoriality.hom` of
  `genericComparisonOverExtension_isIso`, `exactCoverComponent`,
  `exactComparison` and `va3ComponentComparison`.
  `StandardModularHeckeVa3Component` was updated; no endpoint statement changed.

- **New module** `RequestProject/Vasiu/StandardModularActualVa3Component.lean`.
  `actualBoundaryPresentation` — the boundary carrying the three actual generic
  objects carries a Va3 6.2.3 component presentation, from connectedness and the
  `K0` clause of those three objects; `actualModularBoundary_functoriality_hom_isIso`
  and `toricToCover_functoriality_hom_isIso` (the latter a theorem, from the
  class-set computation); `actual_va3ComponentComparison` (field `C`),
  `actual_sourceIntegralComponent` (field `I`) and
  `actual_sourceIntegralComponent_faithfullyFlat` (field `SFF`) over that
  boundary.

- Whole-project `lake build` succeeds (8915 jobs); no `sorry`; the new endpoints
  depend only on `propext`, `Classical.choice`, `Quot.sound`.

# Va3 6.2.3's field `I` at the fixed modular boundary (2026-09-11, later round)

Round target: the next item of the frozen order — the remaining fields of
`Va3Lemma623SourceData` at the modular indices — starting with the integral
component `I` of Va3, Lemma 6.2.3.

- **Repository hygiene.**  The uploaded project snapshot `Vasiu2.zip` and the
  `references/vasiu/archives/*.tar.gz` arXiv source archives were deleted; both
  were already git-ignored build/upload debris, and the extracted sources under
  `references/vasiu/extracted/` are untouched.

- **Build repair** in `RequestProject/Vasiu/StandardModularLevelThreeEvaluation.lean`.
  A whole-project `lake build` failed in this module: `ext x` on an equality of
  ring homomorphisms out of the affine level-three ring elaborated through the
  `MvPolynomial` extensionality lemma, so `x` had the base-ring type and
  `Ideal.Quotient.mk_surjective x` no longer typechecked.  The step is now
  `refine RingHom.ext fun x => ?_` followed by
  `Ideal.Quotient.mk_surjective (I := levelIdeal A) x`.  Nothing mathematical
  changed.

- **New module** `RequestProject/Vasiu/StandardModularVa3SourceIntegralComponent.lean`.
  Va3, Lemma 6.2.3 selects an open-and-closed *integral* component `C''_p` of
  the auxiliary source model over its finite Galois base, together with the
  identification of the ambient generic fibre with the scalar-extended
  Hodge-cover Shimura variety and of the component generic fibre with the
  selected Shimura component.  That is the structure `Va3SourceIntegralComponent`,
  the field `I` of `Va3Lemma623SourceData`.  It is now constructed at the fixed
  modular boundary:

  * `hom_eq_of_iso_specRat` — two morphisms into `Spec ℚ` out of a scheme
    isomorphic to `Spec ℚ` coincide;
  * `arithmeticBaseMap_genericMap_isIso`, `sourceBase_genericMap_isIso` — the
    arithmetic generic base maps of a transfer datum over the fixed boundary are
    isomorphisms, both of their sides being `Spec ℚ`;
  * `exists_coverGenericComparison` — the base change of the Hodge-cover generic
    Shimura variety along the source arithmetic base map *is* Va3's cover-side
    generic object `coverGenericOverExtension`, compatibly with the two
    structure morphisms over the Galois generic base; the proof identifies the
    two cospans by `pullbackIsoOfIsoSquare` and the uniqueness of morphisms into
    `Spec ℚ`;
  * `ambientGenericIso`, `ambientGenericIso_over` — hence the generic fibre of
    the base-changed cover model is that object; the identification is the base
    change of the generic-fibre identification carried by the cover integral
    canonical model;
  * `connectedSpace_sourceModel` — the source model over the trivial Galois base
    is connected whenever the cover model is (the base change is along an
    isomorphism of arithmetic bases);
  * `sourceIntegralComponent` — the resulting `Va3SourceIntegralComponent`, for
    an arbitrary component comparison `C`: the component is the whole connected
    source model, and the component identification is the restriction of the
    ambient one, both inclusions being isomorphisms.

- **At the exact production index.**
  `M1Production.connectedSpace_fixedModularCoverModel` — the cover model of
  `fixedModularTransferData` is connected (it is isomorphic to the integral fine
  level-three model, the spectrum of a domain for `p ≥ 5`);
  `M1Production.fixedModularVa3SourceIntegralComponent` — Va3's field `I` at
  that index; and `M1Production.fixedModularVa3SourceDataProducerExactCI` — the
  source-data producer with `E`, `A`, `C`, `I`, `hrestrict` and `hp2` all
  supplied internally.

- Whole-project `lake build` succeeds; no `sorry`; the new results depend only
  on `propext`, `Classical.choice`, `Quot.sound`.

# The finite-level tower over the fixed integral level-three model, and Va3 6.2.3's field `A` (2026-09-10)

Round target: the frontier item "an actual compact-open finite-level tower over
the fixed level-three model, to discharge `baseTower` and `IsNonconstant`",
plus one further field of `Va3Lemma623SourceData`.

- **Build repair** in `RequestProject/Vasiu/SmoothSourceExtensionData.lean`.
  A whole-project `lake build` from a clean checkout failed in this module:
  inside the structure instance `trivialGaloisBase_sourceExtensionData` the
  goals `Smooth (id)` and `IsIso (id)` were not solved by `infer_instance`, and
  the final `simp` left the pullback-invariance goal open.  The two identity
  instances are now pinned with `inferInstanceAs` at the fully elaborated type,
  and the last clause is discharged by the exact library lemma
  `Va3FiniteGaloisBase.genericBaseChangeAction_toHom_fst`.  No statement was
  weakened.

- **New module** `RequestProject/Vasiu/StandardModularIntegralLevelThreeCyclotomic.lean`.
  The primitive cube root of unity of the fine level-three modular algebra,
  over an *arbitrary* base ring (previously available only over `Q`):
  * `b`, `c`, `c_isUnit`, `quadratic_relation` (`3B^2 + 3BC + C^2 = 0`),
    `b_isUnit`, `b_add_c_isUnit`;
  * `zeta = B/(B + C)`, `zeta_pow_three`, `zeta_cyclotomic`;
  * `cycMap : R[X]/(X^2 + X + 1) -> CoordinateRing R` with
    `cycMap_comp_algebraMap`: the integral level-three algebra is an algebra
    over the integral cyclotomic base, over `R`.

- **New module** `RequestProject/Vasiu/StandardModularLevelThreeComponentTower.lean`.
  An actual `FiniteLevelTower` over the fixed integral fine level-three modular
  model over `Spec O_(v)`, built from its connected-component (determinant)
  quotients: level `true` is `Spec O_(v)[zeta_3]`, reached by `Spec` of
  `cycMap`; level `false` is `Spec O_(v)`; the transition is the actual
  cyclotomic spectrum map, proved finite, etale (for `p >= 5`) and surjective,
  and **not** an isomorphism, so `tower_isNonconstant` holds.

- **Production signature.**  `M1Production.fixedModularTransferData` no longer
  takes a finite-level tower: `fixedModularBaseTower` is the constructed one,
  `fixedModularBaseTower_isNonconstant` and
  `fixedModularTransferData_baseTower_isNonconstant` discharge the anti-vacuity
  clause consumed by `modularHonestM1Witness`.  Live caller inputs at the fixed
  boundary drop from three to two (`hEP`, `coverModel_proEtale`,
  `coverModel_isICM` minus the tower).

- **New module** `RequestProject/Vasiu/StandardModularVa3SourceExtensionData.lean`.
  Va3 6.2.3's healthy-base-change package `A` at the fixed modular boundary:
  the boundary's healthy-regular class *is* the smooth class
  (`coverGenericShimuraVariety_testClass`,
  `targetGenericShimuraVariety_testClass`) and the modular arithmetic base map
  is an isomorphism, hence smooth, so
  `SmoothSourceExtensionData.trivialGaloisBase_sourceExtensionData` applies:
  `modularVa3SourceExtensionData`.  The focused producer
  `fixedModularVa3Lemma623SourceData` (exposed at the production index as
  `M1Production.fixedModularVa3SourceDataProducer`) therefore supplies four of
  the seventeen fields internally: `E`, `A`, `hrestrict`, `hp2`.

- **Verification.**  Whole-project `lake build` succeeds; the new modules
  contain no `sorry`/`admit`, and every new theorem depends only on `propext`,
  `Classical.choice`, `Quot.sound`.

- **Honest scope.**  The two levels of the new tower are the component
  quotients at level three and level one, not the full lattice of prime-to-`p`
  compact open subgroups; Va3 6.1.2's two deep cover clauses
  (`coverModel_proEtale`, `coverModel_isICM`) and the remaining thirteen fields
  of `Va3Lemma623SourceData` are untouched.

# `O(PGL2) -> O(SL2)` is faithfully flat: the `SL2 -> PGL2` central-isogeny premise is now a theorem (2026-09-10)

Round target: the last open clause of the retained classical premise
`ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny`, namely faithful
flatness of the coordinate map of the constructed `SL2 -> PGL2` (the type-`A_1`
central isogeny `G_1^der -> G^der` of `prop:good-cover` and `thm:abelian-main`
in `Vasiu_integral_models_streamlined.tex`).  Centrality, finiteness of the
kernel, flatness of the kernel and finite presentation of the coordinate map
were already proved; `centralIsogeny_of_faithfullyFlat` had reduced the premise
to faithful flatness alone.

- **New module** `RequestProject/Vasiu/ModularCurveSL2SignInvolution.lean`.
  * `exists_factor_of_det_eq_one` — a `GL2`-point of determinant one factors
    through `O(SL2)`; the contravariant universal property of the
    determinant-one subgroup, proved from the kernel description of
    `specialLinear`.
  * `slSignHom` — the sign involution `g |-> -g` of `SL2` as a `Q`-algebra
    endomorphism of `O(SL2)`, obtained by factoring the negated tautological
    point; `slSignHom_slEntry00`, …, `slSignHom_involutive`.
  * `representation_neg`, `negTautPoint_comp_coordinatePullback`,
    `slSignHom_fixes_adjointImage` — `Ad(-g) = Ad(g)`, so the involution fixes
    the adjoint image subalgebra `S` pointwise: this is the `mu_2`-action whose
    invariants contain `O(PGL2)`.
  * `parityEven`, `parityOdd`, `span_gen_top`, `parityEven_mem`,
    `parityOdd_mul_entry_mem` — the parity decomposition: `1` and the four
    matrix entries generate `O(SL2)` over `S`, the even part of every element
    lies in `S`, and the odd part times any entry lies in `S`.

- **New module** `RequestProject/Vasiu/ModularCurveSL2AdjointInjective.lean`:
  `coordRingHom_injective` — **the constructed `SL2 -> PGL2` is schematically
  dominant**.  Proof: over the rank-two free extension
  `O(GL2)[s]/(s^2 - det^{-1})` (injective by the monic-division argument
  `algebraMap_sqrtRing_injective`) the scaled matrix `s.g` has determinant one,
  so it defines a point factoring through `O(SL2)`; the adjoint representation
  does not see the scalar `s`
  (`ModularCurveToricTarget.representation_scalar_eq_one`), so this point
  restricts to the identity on the adjoint image.  An element of `O(PGL2)`
  dying in `O(SL2)` therefore dies in the free extension, hence is zero.

- **New module** `RequestProject/Vasiu/ModularCurveSL2FaithfullyFlat.lean`.
  * `adjEquiv` — with injectivity and `range_coordRingHom`, `O(PGL2)` is
    identified with the adjoint image subalgebra of `O(SL2)`.
  * `sum_coord_smul_gen` — the **dual-basis identity**: with `p` the even and
    `q` the odd part, `1.p(x) + a.(q(x)d/2) + b.(-q(x)c/2) + c.(-q(x)b/2) +
    d.(q(x)a/2) = x`, using `ad - bc = 1`.
  * `moduleProjective`, `moduleFlat`, `moduleFaithfullyFlat`,
    `coordRingHom_faithfullyFlat` — hence `O(SL2)` is a projective, and then a
    faithfully flat, `O(PGL2)`-module (no maximal ideal expands to the unit
    ideal, because the even-part coordinate function is an `O(PGL2)`-linear
    retraction sending `1` to `1`).  Note that `O(SL2)` is *not* free over
    `O(PGL2)`; the argument is a genuine projectivity argument.
  * `standardSL2AdjointCentralIsogeny`, `targetSL2AdjointCentralIsogeny` —
    **the retained classical premise is now a theorem**, both for the standard
    morphism and at the target morphism consumed by the transfer data.

- **Production input removed.**  `standardDerivedCentralIsogeny` is no longer a
  caller argument anywhere: `ModularCurveLiteralSemantics` now carries it as a
  proved theorem, and it has been deleted from the signatures of
  `ModularCurveLiteralSemantics.correctedPreabelianTransferData`, of the
  cover-normalization chain in `StandardModularCoverNormalization`
  (`coverToAdjointFiniteTripleMap`, `coverToAdjointFiniteMap`,
  `coverGenericFunctoriality`, `coverGenericToBaseModel`,
  `coverNormalizationMorphism`, `coverNormalizationModel`,
  `correctedPreabelianTransferDataOfBase`), and of the `M1Production`
  producers (`modularTransferData`, `fixedModularTransferData`, and everything
  stated at them).  The live M1 caller model/source arguments drop accordingly.

# The scheme-theoretic `SL2 -> PGL2` kernel is `mu_2`; the isogeny is finite and of finite presentation (2026-09-09)

Round target: the retained classical premise
`ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny`, i.e. the
statement that the constructed standard map `SL2 -> PGL2` — the type-`A_1`
central isogeny `G_1^der -> G^der` of `prop:good-cover` and `thm:abelian-main`
in `Vasiu_integral_models_streamlined.tex` — is a central isogeny.  Before this
round, centrality of the kernel was proved and flatness was automatic; the
`Module.Finite` clause and the whole fppf-surjectivity clause were classical.

- **New module** `RequestProject/Concrete/GeneralLinearCoordinateGenerators.lean`:
  `algHom_algebraMap_eq_aeval`, `aeval_mem_adjoin_range` and
  `adjoin_range_entry_eq_top_of_det_eq_one`.  The last says that a surjective
  `k`-algebra map out of `k[GL_n]` that sends the universal determinant to `1`
  makes the target generated by the `n^2` entry images alone: the inverted
  determinant contributes no generator.

- **New module** `RequestProject/Vasiu/ModularCurveSL2KernelCoordFinite.lean`:
  the tautological `SL2`-point over the kernel's own coordinate algebra
  (`tautPoint`, `tautPoint_mem`) turns the already proved point-level
  identification of the kernel with `mu_2` into the scheme-theoretic statement
  `kernelCoord_moduleFinite : Module.Finite Q (O(SL2)/I)`: the kernel's
  coordinate algebra is generated by one element `a` with `a^2 = 1`.  This
  discharges the `Module.Finite` clause of `IsCentralIsogeny` for this
  morphism; `centralIsogeny_of_fppfSurjective` records the reduction.

- **New module** `RequestProject/Vasiu/GL2AdjointEntryFormulas.lean`:
  `det_smul_inv_eq_adjugate`, `conj_entry_mul_det`, `conj_coord_mul_det`,
  `sl2Basis_matrix_val` and `representation_mul_det` compute the nine entries
  of the adjoint action of `GL2` on `sl2`, multiplied by the determinant, as
  the quadratic expressions `ad+bc, -ac, bd; -2ab, a^2, -b^2; 2cd, -c^2, d^2`.

- **New module** `RequestProject/Vasiu/ModularCurveSL2FiniteOverAdjoint.lean`:
  from those formulas together with `ad - bc = 1`, every product of two matrix
  entries lies in the image of the adjoint coordinate algebra inside `O(SL2)`
  (`slEntry00_sq_mem`, `slEntry00_slEntry01_mem`, `slEntry00_slEntry11_mem`, …).
  Hence the four entries are integral over that image and generate `O(SL2)`, so
  `moduleFinite_adjointImage` and then `coordRingHom_finite`: **the constructed
  `SL2 -> PGL2` is a finite morphism**.  The adjoint coordinate algebra being
  Noetherian, `coordRingHom_finitePresentation` follows, and
  `centralIsogeny_of_faithfullyFlat` shows the retained classical premise now
  follows from **faithful flatness of `O(PGL2) -> O(SL2)` alone**.

- **Docstring correction** in `RequestProject/Vasiu/ModularCurveToricTarget.lean`
  (`centralIsogeny_of_kernel_finite`): it now points at the two modules above
  and records that only faithful flatness remains classical.

No `sorry`, no new axiom; the whole project builds.

# Va3 6.2.3's component comparison at the production index; SL2 kernel = mu_2 on points (2026-09-09)

- **New declarations in** `RequestProject/Vasiu/M1Production.lean`:
  * `M1Production.modularVa3GenericComponentComparison` inhabits the existing
    structure `Va3GenericComponentComparison` at the exact
    `M1Production.modularTransferData` index, using the already proved
    reflex-generated trivial Galois base `E` and the already proved actual
    comparison base `K0 = Frac(W(F-bar_p))`.  It is a direct application of
    `Va3GenericComponentComparison.ofGeometricallyConnectedOfIsIso`; no new
    sufficient-condition structure was introduced.  Three inputs remain, all
    naming the caller-selected `ModelGeometryBoundary`.
  * `M1Production.modularVa3GenericComponentComparison_comparisonBase` checks by
    `rfl` that the comparison base of the produced datum is Va3's `K0`.

- **New module** `RequestProject/Vasiu/StandardModularComponentComparisonObstruction.lean`:
  `isEmpty_schemeConnectedComponent`,
  `isEmpty_component_emptyGenericBoundary`,
  `exists_boundary_without_generic_components` and
  `not_forall_exists_component` prove that no represented connected component
  exists over the already constructed degenerate boundary, so Va3 6.2.3's
  selected target component cannot be a function of the model-geometry
  boundary.  This is the precise reason the modular production path still
  carries an arbitrary `B`.

- **New module** `RequestProject/Vasiu/ModularCurveSL2KernelMu2.lean`:
  `det_matrix_point`, `determinantElement_eq_one_of_mem_specialLinear`,
  `representation_scalar_eq_one`, `kernel_points_scalar`,
  `mem_kernel_of_scalar` and `mem_kernel_points_iff_mu2` identify the kernel of
  the constructed `SL2 -> PGL2` with `mu_2` on algebra-valued points.

- **Changed** `RequestProject/Vasiu/ModularCurveToricTarget.lean`:
  `centralIsogeny_of_kernel_finite` no longer takes a `Module.Flat Q` argument
  (flatness over a field is automatic), so the retained classical premise
  `SGA3StandardSL2AdjointCentralIsogeny` reduces to exactly two facts.

- **Verification:** whole-project `lake build` succeeds; `#print axioms` on all
  new results reports only `propext`, `Classical.choice`, `Quot.sound`; no
  `sorry` anywhere in `RequestProject`.

# CM finite-adelic comparison, and Va3 6.2.3's component clause at K0 (2026-09-08d)

- **New module** `RequestProject/External/FLT/FiniteAdeleBaseChange.lean`
  (Mathlib + `AdicCompletionEmbedding` only): functoriality of the finite adele
  ring along an integral extension `A -> B` of Dedekind domains.
  * `VasiuICM.FiniteAdeleBaseChange.below`: the contraction `w |-> w cap A` as a
    map of height-one spectra (nonzero because `B` is integral over `A`);
  * `finite_fiber_below`, `finite_preimage_below`: only finitely many primes of
    `B` lie over a prime of `A`, so preimages of finite sets are finite;
  * `mapAdeles : A_{F,f} ->+* A_{L,f}`, assembled from the local embeddings
    `F_v -> L_w`, well defined because those embeddings reflect integrality;
  * `mapAdeles_apply_of_comap`, `mapAdeles_diagonal`: the coordinate formula at a
    place lying over a prescribed place, and compatibility with the two diagonal
    embeddings;
  * `evalPlace`, `evalPlaceAlg`, `evalPlace_surjective`: evaluation of a finite
    adele at a single place, as a surjective algebra homomorphism;
  * `mapAdeles_continuous`: continuity for the restricted-product topologies,
    via the universal property `RestrictedProduct.continuous_dom`.

- **New module** `RequestProject/Vasiu/ModularCurveCMFiniteAdeleComparison.lean`:
  the comparison map of the actual CM field `K` of `CMCocharacterDescent`, at its
  actual ring of integers `GaussianInt`.
  * `mapAdelesCM : A_{Q,f} ->+* A_{K,f}` and `mapAdelesCM_continuous`;
  * `tensorMap : K (x)_Q A_{Q,f} ->a[K] A_{K,f}`, the finite-adelic comparison
    map recorded in `CURRENT_FRONTIER.md` as the next step after the local
    decomposition;
  * `blockProjection_tensorMap`: above every rational prime `v` the block of
    `tensorMap` is exactly the proved local decomposition map
    `K (x)_Q Q_v -> prod_{w | v} K_w` precomposed with evaluation at `v`;
  * `blockProjection_tensorMap_surjective`: every element of `prod_{w | v} K_w`
    is a block of an element of the image, for every `v`;
  * `tensorMap_injective`: the comparison map is injective, by injectivity of the
    local decomposition plus the rational basis coordinates `coordProj`.
  Global surjectivity (equivalently the integral statement at almost every place)
  is *not* claimed, and no Artin/CM Galois-action statement is claimed.

- **New module** `RequestProject/Vasiu/StandardModularVa3K0ComponentConnectedness.lean`:
  Va3 Lemma 6.2.3's clause "each connected component of the cover over `K0` is
  geometrically connected over `K0`" is now available at Va3's own comparison
  base `K0 = Frac(W(F-bar_p))`, not only over an abstract field containing a
  primitive cube root of unity: `geometrically_connectedSpace_component_K0`,
  `geometricallyConnected_component_levelThreeBase_K0`,
  `geometrically_connectedSpace_component_baseChange_K0`, together with
  `not_preconnectedSpace_base_K0` recording that this base genuinely splits, so
  the clause has to be proved componentwise.

- **Verification**: focused `lake build` of the three modules succeeds;
  `#print axioms` on `mapAdeles_diagonal`, `mapAdeles_continuous`,
  `evalPlace_surjective`, `blockProjection_tensorMap`,
  `blockProjection_tensorMap_surjective`, `tensorMap_injective`,
  `geometricallyConnected_component_levelThreeBase_K0` and
  `not_preconnectedSpace_base_K0` reports only `propext`, `Classical.choice`,
  `Quot.sound`.  No `sorry` occurs in the new modules.

# Componentwise geometric connectedness of the split fine level-three base (2026-09-08c)

- **New module** `RequestProject/Verified/ProductSchemeConnectedComponents.lean`
  (Mathlib only): the componentwise form of Va3 6.2.3's geometric-connectedness
  clause for a base that has already split.
  * `VasiuICM.algEquivProdQuotient`: Chinese remainder theorem for two coprime
    ideals with zero intersection, as an isomorphism of algebras over the base
    ring (not merely of rings).
  * `VasiuICM.isClopen_range_comap_fst` / `..._snd`,
    `VasiuICM.mem_range_comap_fst_or_snd`,
    `VasiuICM.disjoint_range_comap_fst_snd`: the two pieces of `Spec (R x S)`
    are disjoint, cover, and are open and closed; hence
    `VasiuICM.connectedComponent_eq_range_comap_fst` / `..._snd`: when the
    factors have preconnected spectra these two pieces are exactly the
    connected components.
  * `VasiuICM.geometrically_connectedSpace_component_of_prod`: every open
    immersion into `Spec (R x S)` whose range is a connected component is
    geometrically connected over the base field, provided both factors are.
  * `VasiuICM.geometrically_connectedSpace_component_of_algEquiv_prod` and
    `VasiuICM.geometrically_connectedSpace_component_of_iso_prod`: the same
    statement for an algebra merely isomorphic to such a product, resp. for a
    scheme merely isomorphic over the base to its spectrum.
  * `VasiuICM.pullbackBaseChangeIso` and
    `VasiuICM.geometrically_connectedSpace_component_pullback_of_algEquiv_prod`:
    the base change `Spec A x_{Spec k} Spec K0` is `Spec (K0 tensor_k A)` over
    `Spec K0`, so if that base change splits into two geometrically connected
    factors then every connected component of it is geometrically connected
    over `K0`.  Nothing is assumed about connectedness of `Spec A`.
  * `VasiuICM.not_preconnectedSpace_primeSpectrum_prod` and
    `..._of_algEquiv_prod`: such a base really is disconnected, so the
    componentwise statement is not a disguised connectedness statement.

- **New module** `RequestProject/Vasiu/StandardModularLevelThreeSplitComponents.lean`:
  the application to the *actual* fine level-three base of this repository, over
  an arbitrary characteristic-zero field `K` containing a primitive cube root of
  unity `w` (for instance Va3's comparison base `K0`, which is proved elsewhere
  in this repository to contain such a root).
  * `splitting`: `K tensor_Q CoordinateRing` is the product of the two
    cyclotomic components `Comp w` and `Comp (-w-1)`, as `K`-algebras; the two
    linear factors of `X^2 + X + 1` are coprime (their difference `2w+1` is a
    unit because its square is `-3`) and their product vanishes.
  * `not_preconnectedSpace_base`: that base is disconnected.
  * `geometrically_connectedSpace_component_baseK`: *every* connected component
    of it is geometrically connected over `K`.
  * `geometrically_connectedSpace_component_baseChange`: the same for the
    base change `Spec CoordinateRing x_{Spec Q} Spec K`.

- **New module** `RequestProject/Conditional/Va3SplitComponentGeometricConnectedness.lean`:
  * `VasiuICM.coverComponentOverK0_geometricallyConnected_of_split` supplies the
    field `Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`
    (Va3 6.2.3, line 4712) from a splitting of the `K0`-base change, i.e. in
    exactly the situation where the previously available derivation from
    geometric connectedness of the cover over the generic base does not apply.
  * `VasiuICM.geometricallyConnected_component_levelThreeBase`: the modular
    statement in represented (`SchemeConnectedComponent`) form.

- **New module** `RequestProject/Verified/FiniteProductSchemeComponents.lean`
  (Mathlib only): the same componentwise statements for a product indexed by an
  arbitrary finite type, since a Shimura variety over its reflex field generally
  splits into more than two geometric components.  The pieces of
  `Spec (Pi i, R i)` cut out by the factors are clopen, pairwise disjoint and
  cover (`isClopen_range_comap_eval`, `exists_mem_range_comap_eval`,
  `disjoint_range_comap_eval`), hence are exactly the connected components when
  the factors have preconnected spectra
  (`connectedComponent_eq_range_comap_eval`); and every connected component of
  `Spec (Pi i, R i)` is geometrically connected over the base field when every
  factor is (`geometrically_connectedSpace_component_of_pi`), likewise for an
  algebra merely isomorphic to such a product
  (`geometrically_connectedSpace_component_of_algEquiv_pi`).  The projection
  onto a factor is an open immersion because the factor is the localization of
  the product away from the corresponding idempotent.

- **Axioms:** all new results depend only on `propext`, `Classical.choice`,
  `Quot.sound`; no `sorry`.

# Component clauses of the going-up comparison, from geometric connectedness (2026-09-08b)

- **New module** `RequestProject/Verified/GeometricallyConnectedComponents.lean`
  (Mathlib only): a geometrically connected scheme over a field is connected
  (`connectedSpace_of_geometricallyConnected`); an open immersion whose range is
  a topological connected component of a connected scheme is an isomorphism
  (`isIso_of_isOpenImmersion_of_range_eq_connectedComponent`); hence every
  connected component of a geometrically connected scheme over a field is again
  geometrically connected (`geometrically_connectedSpace_component_inclusion`).
  Geometric connectedness is stable under base change
  (`geometrically_connectedSpace_pullback_snd`), so every connected component of
  a base change is geometrically connected over the new base
  (`geometrically_connectedSpace_component_of_pullback`).  The module also
  proves that the canonical map out of the base change of a subscheme is the
  base change of its inclusion (`isPullback_pullbackLift_comp`), hence an open
  and a closed immersion when the inclusion is
  (`isOpenImmersion_pullbackLift_comp`, `isClosedImmersion_pullbackLift_comp`),
  and that a connected clopen subscheme is a connected component
  (`range_eq_connectedComponent_of_clopen_immersion`).

- **New module** `RequestProject/Conditional/Va3ComponentGeometricConnectedness.lean`:
  two of the clauses of `Va3GenericComponentComparison` are now *proved* rather
  than assumed.
  * `coverComponentOverK0_geometricallyConnected_of_geometricallyConnected`
    supplies the `K₀`-level geometric-connectedness clause (Va3 6.2.3, line
    4712) from geometric connectedness of the selected cover component over the
    generic base.
  * `extendedTargetComponent` builds the component over the finite Galois base
    as the scalar extension of the chosen component `C`, and
    `exists_targetComponentBaseChangeIso` gives `targetComponentBaseChangeIso`
    together with its commuting clause, from geometric connectedness of `C`.
  * `Va3GenericComponentComparison.ofGeometricallyConnected` assembles a full
    component comparison, leaving only the Shimura-theoretic matching of the
    two components as an input.
  * `SchemeConnectedComponent.irreducibleSpace_carrier`: a represented component
    of a locally noetherian scheme with integral local rings is irreducible.
  * `SchemeConnectedComponent.transport` and
    `SchemeConnectedComponentIsoAlong.ofIsIso` transport a represented component
    along an isomorphism, so that
    `Va3GenericComponentComparison.ofGeometricallyConnectedOfIsIso` produces the
    *whole* comparison datum — including the `comparison` clause — whenever the
    base-changed finite Shimura morphism is an isomorphism, from geometric
    connectedness of the chosen component alone.

- **New module** `RequestProject/Verified/ConnectedComponentIrreducible.lean`:
  the scheme-theoretic form of the §8.1 step "a connected component of a smooth
  special fibre over an algebraically closed field is irreducible".  A space in
  which every point has an irreducible open neighbourhood has open irreducible
  components, so connected and irreducible components coincide
  (`connectedComponent_eq_irreducibleComponent_of_locallyIrreducible`); on the
  spectrum of a noetherian ring with integral localizations every point has such
  a neighbourhood (`exists_isOpen_isIrreducible_mem_primeSpectrum`); hence on a
  locally noetherian scheme with integral local rings every connected component
  is irreducible (`isIrreducible_connectedComponent_of_stalk_isDomain`) and a
  connected such scheme is irreducible
  (`irreducibleSpace_of_connected_of_stalk_isDomain`).  Finally
  `exists_genericPoint_connectedComponent_of_stalk_isDomain` formalizes the
  companion sentence: a closed ramification locus containing the generic point
  of a component contains the whole component.

- **Axioms:** all new results depend only on `propext`, `Classical.choice`,
  `Quot.sound`; no `sorry`.

# Both fine level-three components are geometrically connected (2026-09-08)

- **Update:** the component presentation module is now generic in the *base
  field* as well as in the chosen primitive cube root: `Base K`,
  `universalRootBase K`, `componentEquiv`, `component_isDomain` hold for any
  characteristic-zero field `K` containing a primitive cube root of unity, and
  `component_geometricallyConnected` gives geometric connectedness of the
  corresponding component over `K`.

- **New module** `RequestProject/Vasiu/StandardModularFineLevelThreeComponentCurveGeneric.lean`:
  the affine-line localization presentation of the cyclotomic component attached
  to an *arbitrary* primitive cube root `w` (`componentEquiv`,
  `component_isDomain`), together with its specialization to the second
  component (`secondRoot`, `factor_secondRoot`, `componentIdeal_secondRoot`,
  `secondFactorEquiv`, `secondFactor_isDomain'`).  This is the "scalar twist"
  case named in `TASK_STATE.md`.

- **New module** `RequestProject/Vasiu/StandardModularComponentGeometricConnectedness.lean`:
  `firstFactor_geometricallyConnected` and `secondFactor_geometricallyConnected`
  — both actual components of the fine level-three base are geometrically
  connected over their base field, obtained from the general criterion in
  `RequestProject/Verified/GeometricallyConnectedPolynomialLocalization.lean`.

- Whole-project `lake build` succeeds (8836 jobs, no `sorry`, only the standard
  axioms `propext`, `Classical.choice`, `Quot.sound`).

# Semantic gate subsystem removed; geometric connectedness of polynomial-localization components (2026-09-07)

- **Removed (user directive)** the whole semantic gate / audit subsystem: the
  Lean directory `RequestProject/Audit/` (attribute registry, environment gates,
  gate report/tests, source-type census, toy models, all `*Gate.lean` and
  `*Guards.lean`), the generated `AUDIT/` artifacts, the gate scripts
  (`run_semantic_gates.sh`, `check_source_hygiene.py`, `check_abelian_uve.sh`,
  `check_dieudonne_source_fidelity.sh`, `check_messing_carrier_fidelity.sh`,
  `vasiu_runner_lake_guard.sh`), `SEMANTIC_GATE_SPECIFICATION.md`, every
  `@[moonenv_*]` attribute use, and the gate-only regression files
  `Vasiu/P1SourceBaseRegression.lean`, `Vasiu/P2AUTssActionRegression.lean`,
  `Scratch/DieudonneCrystalAxiomAudit.lean`.  No mathematics was deleted: each
  removed file stated in its own header that it added none.  `AGENTS.md` records
  the new binding constraint.

- **New module** `RequestProject/Verified/GeometricallyConnectedPolynomialLocalization.lean`
  (streamlined source §8.1, proof of `prop:tame-going-up`; Va3 6.2.3
  geometric-connectedness clause).
  - `geometrically_connectedSpace_Spec_of_forall_tensorProduct_isDomain`: if
    `A ⊗_K L` is a domain for every field extension `L/K` then
    `Spec A → Spec K` is `geometrically ConnectedSpace`.
  - `isDomain_tensorProduct_of_isLocalizationAway_polynomial`: the base change of
    a localization `K[X]_f` (`f ≠ 0`) is a domain.
  - `geometrically_connectedSpace_Spec_polynomialLocalization`,
    `..._localizationAway`, `..._affineLine`: the resulting geometric
    connectedness of components presented as polynomial localizations.
  - `geometrically_connectedSpace_of_iso_over_base`,
    `geometrically_connectedSpace_Spec_of_algEquiv_polynomialLocalization`:
    transport along isomorphisms over the base.
  - `isDomain_tensorProduct_baseChange_of_forall_tensorProduct_isDomain`,
    `geometrically_connectedSpace_Spec_baseChange`: stability under enlarging
    the base field (the passage to `K₀`).

- **New module** `RequestProject/Verified/ConnectedLocallyDomainIsDomain.lean`
  (streamlined source §8.1: "a connected component of a smooth special fibre
  over an algebraically closed field is irreducible").
  - `exists_minimalPrime_le_all_of_connected`,
    `minimalPrime_eq_comap_bot_of_localization_isDomain`,
    `isDomain_of_connected_of_forall_localization_isDomain`,
    `irreducibleSpace_of_connected_of_forall_localization_isDomain`: a
    nontrivial noetherian ring with connected spectrum whose localizations at
    primes are domains is a domain, so its spectrum is irreducible.

- All new declarations are `sorry`-free and depend only on `propext`,
  `Classical.choice`, `Quot.sound`.

# The cover model becomes an actual relative normalization; two more Va3 6.2.3 fields (2026-09-07)

- **New module** `RequestProject/Vasiu/StandardModularCoverNormalization.lean`.
  - `coverToAdjointFiniteTripleMap`, `coverToAdjointFiniteMap`: the actual Va3
    §2.4 finite map of Shimura triples/quadruples `(G₁,X₁,H₁,v) → (G^ad,X^ad,H^ad,v)`
    for the modular data, with derived-group map the standard `SL₂ → PGL₂`
    isogeny and level compatibility the already proved modular containment.
  - `coverGenericFunctoriality`: Deligne functoriality applied to that map.
  - `coverToBaseModelHom`, `coverGenericToBaseModel`: the generic-to-model
    morphism in which Va3 6.1.2 takes the normalization, built from the
    functoriality morphism and the base model's own generic-fibre
    identification, with quasi-compactness and quasi-separatedness proved.
  - `coverNormalizationMorphism`, `coverNormalizationModel`,
    `coverNormalizationMorphism_isNormalization`: the actual relative
    normalization (Stacks 035H) and the proof that it is one.
  - `correctedPreabelianTransferDataOfBase`: the transfer carrier with all five
    cover objects constructed.
- **`M1Production.modularTransferData` lost five arguments**: `coverModel`,
  `coverGenericToBaseModel`, `coverNormalization`, `coverNormalization_over`,
  `coverNormalization_isNormalization`.  `coverModel_proEtale` and
  `coverModel_isICM` are now stated at the internally constructed objects.
- **New module** `RequestProject/Vasiu/StandardModularVa3SourceFields.lean`.
  - `healthyRegular_localRingEquivOfEq`: transport of healthy regularity along
    an equality of reflex primes.
  - `hrestrict`: the `hrestrict` field of `Va3Lemma623SourceData`, proved at
    the modular indices.
  - `hp2`: Va3's `p ≠ 2`, from `5 ≤ p`.
  - `modularVa3Lemma623SourceData`: the focused producer supplying `E`,
    `hrestrict` and `hp2` internally (three of seventeen fields), exposed at
    the production index as `M1Production.modularVa3SourceDataProducer`.
- **New module** `RequestProject/Vasiu/StandardModularBaseModelObstruction.lean`.
  - `emptyGenericBoundary`: a model-geometry boundary interpreting every
    generic Shimura variety by the empty scheme.
  - `nonempty_genericFibre_of_surjective`: a faithfully flat model has a
    nonempty generic fibre.
  - `not_isIntegralCanonicalModel_emptyGenericBoundary`,
    `not_forall_exists_baseModel`: over that boundary no integral canonical
    model exists at the modular index, so the base model and its ICM
    certificate cannot be constructed internally while the boundary is a
    parameter.
- **New module** `RequestProject/Vasiu/StandardModularNonconstantTower.lean`.
  - `tower`, `tower_isNonconstant`, `tower_transition_surjective`,
    `tower_transition_finite`: a two-level finite-level tower over the fixed
    modular integral base whose nontrivial transition is the finite étale
    surjective cyclotomic spectrum map and is not an isomorphism.

# `K0` becomes an actual comparison base; the fixed level-three generic scheme; `SL2 -> PGL2` centrality (2026-09-07)

- **Task A (hostile source check).**  Re-read Va3 6.2.3 (`Va3_src/Va3_2003.tex`,
  line 4712) line by line against `Va3FiniteGaloisBase`,
  `Va3CommonStrictHenselization`, `StrictHenselizationFactorization` and
  `Va3GenericComponentComparison`.  The repaired contract is correct: the
  Galois-descent datum is carried at the reflex-generated `E_(p)` and the
  component comparison / geometric-connectedness clause at `K0`.  No further
  base change was needed.
- **New module** `RequestProject/Vasiu/Va3ComponentSplittingRegression.lean`
  (focused negative regression).
  - `not_preconnectedSpace_of_nontrivial_idempotent`: for an arbitrary
    commutative ring, a nontrivial idempotent disconnects the prime spectrum.
  - `not_connected_selfBaseChange`: `Spec Q(zeta_3)` is connected, but
    `Spec (Q(zeta_3) tensor_Q Q(zeta_3))` is not.  So "a connected component
    over the base remains one connected component after an arbitrary splitting
    extension" is not a theorem, and is not the clause Va3 supplies.
- **New module** `RequestProject/Vasiu/StandardModularVa3GeometricBase.lean`.
  - `fractionRingLift`: the fraction-field extension of an injective map of a
    domain into a field, stated generically so that the tautological
    localization structure is used; this resolves the previously recorded
    blocking instance mismatch at the reflex-prime carrier without any diamond.
  - `modularComparisonBase`: Va3's `K0 = Frac(W(F-bar_p))` as an actual
    `Va3GeometricComparisonBase` at the fixed modular reflex prime.
  - `targetComparisonBase`, `reflexGaloisComparisonBase`: the same object at
    the exact index `D.targetPrime.localRing`, i.e. at the index at which the
    `comparisonBase` field of `Va3GenericComponentComparison` is consumed.
  - `componentField_embeds_in_comparisonBase`: at the modular indices `E` is
    trivial while `Q(zeta_3)` embeds in `K0`; the two bases stay apart.
- **`M1Production`**: `modularVa3GeometricComparisonBase` (with
  `modularTransferData_basePrime` and `..._K0`) installs that base at the exact
  production transfer datum.  No caller input was removed.
- **New module** `RequestProject/Vasiu/StandardModularLevelThreeGenericScheme.lean`
  (Task B).
  - `rationalComplexPointsAlgEquiv`: complex points of `Spec R` over `Spec Q`
    are exactly the `Q`-algebra maps `R -> C`.
  - `fineLevelThreeComplexUniformization`: consuming the already proved
    `modularPrincipalThreePeriodEquiv`, the *fixed* fine level-three scheme
    carries an actual `CanonicalShimuraModel.ComplexUniformization` at the
    exact production index `H_p K^p(3)`.
  - `genericBaseToRat`, `fixedGenericStructureMorphism`,
    `fixedGenericShimuraVariety`: the fixed level-three scheme as an actual
    scheme over `ICMGeometry.genericBase (basePrime p hp).localRing`, and as an
    actual `GenericShimuraVariety` whose only argument is the healthy-regular
    test class of the arithmetic base.  No new caller-selected generic scheme
    is introduced, and no canonical-model, Hecke, reciprocity or uniqueness
    claim is made; `ModelGeometryBoundary.genericShimuraVariety` is still the
    object used inside the production transfer datum.
- **Task C (`SL2 -> PGL2`).**  In `ModularCurveToricTarget`:
  - `standardCoverDerivedToAdjoint_kernel_isCentral` is now **proved** from the
    represented quotient machinery (no classical input);
  - `centralIsogeny_of_kernel_finite` certifies exactly what remains classical:
    `Module.Finite Q` and `Module.Flat Q` of the kernel coordinate algebra (the
    statement that the scheme-theoretic kernel is `mu_2`) and fppf
    surjectivity of `O(PGL2) -> O(SL2)`.  The `GL2 -> PGL2` fppf theorem does
    not descend, because `O(GL2) -> O(SL2)` is surjective, not flat.
  - The production premise `SGA3StandardSL2AdjointCentralIsogeny` is retained
    unchanged, so the production signature is unchanged.
- **Counts.**  `HonestM1Witness anti-vacuity clauses: 12 / 14`;
  `Va3Lemma623SourceData fields proved at modular indices: 1 / 17`.
- **Verification.**  Focused builds of every changed and new module and of
  `M1Production` succeed; no `sorry`, `admit`, `axiom` or `@[implemented_by]`
  in any changed or new file; every new endpoint depends only on `propext`,
  `Classical.choice`, `Quot.sound`.

# Va3's `K0` at the modular indices: characteristic zero, `zeta_3`, and the component field (2026-09-07)

- **New module** `RequestProject/Vasiu/StandardModularVa3ComparisonBase.lean`.
  - `wittVector_charZero`: the Witt ring of a perfect field of characteristic
    `p` has characteristic zero.  Proved from scratch (this is not in the
    pinned library): a nonzero natural number factors as `p ^ a * m` with `m`
    prime to `p`, `m` is a unit because its residue is nonzero, and `p` is a
    nonzero element of a domain.
  - `wittFractionField p`: Va3's `K0 = W(F-bar_p)[1/p]` (Va3, line 664), with
    its characteristic-zero instance.
  - `exists_primitive_cube_root`: for `p` different from `3`, `K0` contains an
    element `z` with `z != 1`, `z ^ 3 = 1` and `z ^ 2 + z + 1 = 0`, obtained
    from the Teichmuller lift of a primitive cube root of unity of the residue
    field.
  - `componentFieldEmbedding`: consequently the quadratic component field
    `Q[X]/(X^2+X+1)` carried by the fine level-three coordinate ring embeds
    into `K0`, injectively.
  - `localRingToK0`: the inclusion of the modular reflex-prime local ring into
    `K0` along `Z_(p) -> Q -> K0`, proved injective.
- **What this settles.**  It exhibits, at the modular indices, exactly the
  distinction the repaired Va3 6.2.3 contract preserves: the reflex-generated
  Galois base is trivial, while the component-splitting field `Q(zeta_3)` sits
  inside the geometric comparison base `K0`.
- **Newly discovered dependency defect.**  Turning this into an actual
  `Va3GeometricComparisonBase` needs the arithmetic structure morphism
  `Spec K0 -> Spec Frac(O)` at `O = (basePrime p hp).localRing`, hence
  `IsFractionRing O (Frac O)` at that carrier.  Instance search fails there
  even with raised limits, so the fraction-ring structure of the modular
  reflex-prime local ring has to be established explicitly, mirroring the
  existing `instIsFractionRingIntLocalizedAtRat` for `Z_(p)`.  This is
  recorded inside the existing milestones; no milestone was added, split or
  renamed.
- **Counts unchanged by this round.**  `HonestM1Witness` anti-vacuity clauses
  12 / 14; `Va3Lemma623SourceData` fields proved at modular indices 1 / 17.
  This module is supporting mathematics: it constructs no production field and
  removes no caller input.
- **Verification.**  Focused build of the new module passes; no `sorry`; every
  new declaration reports only `propext`, `Classical.choice`, `Quot.sound`.

# Va3 6.2.3 base repair, and the reflex-generated Galois base at the modular indices (2026-09-07)

- **Specification defect (base conflation) found and repaired.**  Va3, Lemma
  6.2.3 uses two different bases: `Spec(E_(p))`, the Galois extension of the
  target reflex base *generated by the source reflex base*, which carries the
  Galois-descent datum; and `K0 = W(F)[1/p]`, over which connected components
  are compared and geometric connectedness is invoked.  The live contract
  `Va3GenericComponentComparison` demanded geometric connectedness of the
  selected cover component over the fraction field of the reflex-generated
  Galois base.  That is a strictly stronger, differently based clause than the
  source supplies, and it cannot be filled at the modular indices, where all
  reflex fields are the computed field `Q` while the fine level-three curve
  only splits into geometrically connected pieces after `zeta_3` is adjoined.
  The contract now carries `Va3GeometricComparisonBase` (Va3's `K0`) and states
  the clause there.  The `E`-level component identification is retained, is
  documented as the project-level datum along which the descent datum is
  transported, and is proved to imply Va3's own `K0`-level identification
  (`Va3GenericComponentComparison.comparisonOverK0`, with its two projection
  laws).  The component-splitting cyclotomic base is *not* substituted for the
  reflex-generated extension.
- **`E` constructed at the exact modular indices.**  New module
  `RequestProject/Vasiu/StandardModularVa3ReflexGaloisBase.lean`:
  `trivialGaloisBase` builds the identity Galois cover of an arithmetic base
  which is a domain, with its actual finite etale surjective structure map,
  actual trivial group acting by actual automorphisms, and the actual
  categorical-quotient property; `modularReflexGaloisBase` specializes it at
  the fixed modular reflex prime; `targetReflexGaloisBase` gives it at the
  exact index `D.targetPrime.localRing` consumed by the field `E` of
  `Va3Lemma623SourceData`, for every modular transfer datum.
  `modularReflexData_isTrivial` records the arithmetic justification: all
  modular reflex fields agree, the target prime is the base prime, and the
  reflex-prime localization map is an isomorphism.
  `M1Production.modularVa3ReflexGaloisBase` pins the construction at the exact
  production transfer datum, and `modularVa3ReflexGaloisBase_baseMap` proves it
  is the identity cover.
- **Counts.**  `HonestM1Witness` anti-vacuity clauses 12 / 14 (unchanged; the
  two open clauses remain `tower_nonconstant` and `transfer_nontrivial`).
  `Va3Lemma623SourceData` fields proved at modular indices: 1 / 17 (`E`).  No
  `C` is asserted; nothing here claims that the identity base splits a
  connected component.
- **Verification.**  Focused builds of the changed source-data module, the
  corrected component-normalization module, `R6Regression`,
  `StandardModularAdelicPeriodEquivalence` and `M1Production` all pass with no
  errors and no `sorry`; every new load-bearing declaration reports only
  `propext`, `Classical.choice`, `Quot.sound`.
- **Milestones.**  The fixed four-milestone taxonomy is unchanged.

# Second-line merge: the uploaded snapshot is merged into the repository (2026-09-07)

- **What was merged.**  The uploaded project snapshot (859 Lean modules) was
  merged into this repository, which had 436.  The two lines had a common
  ancestor: the snapshot already contained this line's work up to the
  `Hom(A,V)=0` round, and had continued with a further ~425 modules
  (`RequestProject/Vasiu/`, `RequestProject/External/`, and large additions
  under `Conditional/`, `Concrete/`, `Verified/`, `Crystalline/`).  For every
  file present in both, the snapshot's version was taken: it is the later one,
  and in the divergent cones (`RepresentedGroupBoundary`, the fraction-field
  deconflation of the AE.3 source package, the level layers of the good Hodge
  cover) it deliberately retires declarations this line still had, with its own
  guards asserting they are gone.  The three modules only this line had —
  `RequestProject/Audit/Registry.lean`, `GateReport.lean`, `GateTests.lean`,
  i.e. the semantic-gate infrastructure — were kept, together with
  `scripts/run_semantic_gates.sh` and the living Markdown documents.  The
  snapshot's `docs/` tree, `references/`, `third_party/` and its top-level
  reports were added; the previous `README.md` and `PROJECT_STATUS.md` of this
  line are preserved under `docs/pre_merge_aristotle_line/`.
- **Repairs needed by the merge.**
  - `RequestProject/Vasiu/R6Regression.lean` did not elaborate in the uploaded
    snapshot: it was written against an older `CorrectedPreabelianTransferData`
    (rational integral levels, `pointsMap_mem_base_level`, an identity
    localization map).  It now uses the current finite-adelic levels, the
    p-adic level compatibility, and the current reflexive-localization and
    generic-map statements.
  - The semantic-gate fixtures in `RequestProject/Audit/GateTests.lean` were
    updated to the merged architecture: the central-isogeny notions are now the
    unconditional `AffineGroupHopf.Hom.IsCentralIsogeny` / `IsCentralQuotient`;
    the good-Hodge-cover carrier has three actual level layers instead of one
    `levelCompatibility` field; `vasiu_theorem_6_5_1_1_acd` replaces
    `vasiu_theorem_6_5_1_1`; the AE.3 radicality hypothesis is checked in its
    scope-accurate namespace `VasiuICM.IntegralFractionFieldClosure`; the
    schematic closure is checked on the π-localized
    `PiGenericFibreSubgroupData`; the fraction-field ban applies to the public
    §4.3.6 modules only, the amalgamated closure datum being the declared
    §4.3.7(3) integral auxiliary; and the model-geometry boundary guard now
    forbids the three retired predicate fields instead of inspecting their
    former interpretations.
  - The fixture harness runs the gates scoped to its own module
    (`runGatesOnScoped`), so the whole-project Gate G5a walk happens once, in
    the report runner.
  - Gate scope: `RequestProject.Vasiu` and `RequestProject.External` are
    excluded for now, like `Scratch` and `Audit`; bringing the merged clusters
    into the audited surface is clean-up work, not part of this merge.
- **Verification.**  `lake build` builds all 862 modules; no `sorry`, `admit`,
  `axiom`, `unsafe`, `native_decide` or `@[implemented_by]` anywhere under
  `RequestProject/`.

# Repository clean-up — merge check and residual debris removal (2026-09-05)

- **Merge.**  Nothing to merge: the repository has a single line of development
  (one branch, clean working tree, no side branches outstanding), so the merged
  documentation set produced by the 2026-08-26 clean-up is already the current
  state.
- **Residual debris removed.**  The re-appeared downloaded source archive
  `VasiuFormalization-main.zip` was deleted, and the generated `AUDIT/`
  directory is again untracked and git-ignored (it is rewritten by every build
  and by `scripts/run_semantic_gates.sh`; a freshly regenerated copy is present
  in the working tree so the gate runner passes out of the box).  This restores
  the state already documented in `README.md`.
- **Script executable bits restored.**  `scripts/*.sh` and
  `scripts/check_source_hygiene.py` are executable again, so
  `./scripts/run_semantic_gates.sh` runs directly.
- **No mathematical content changed.**  No `.lean` file was modified.
  Verification after the clean-up: `lake build` succeeds (8299 jobs, 0 errors);
  `scripts/run_semantic_gates.sh` exits 0 — source hygiene PASS, gates PASS,
  0 violations, 116 findings recorded, 30/30 regression expectations met, no
  Lean metaprogram panic; no `sorry`, `admit`, `axiom`, `unsafe`,
  `native_decide` or `@[implemented_by]` anywhere in `RequestProject/`.

# Repository clean-up — documentation consolidation and removal of debris (2026-08-26)

- **Documentation merged.**  The 205 per-round report / audit / feasibility /
  checkpoint Markdown files at the top level were merged into a single archive
  `ROUND_REPORTS.md` (one section per original file, headed by its original
  filename and carrying its opening summary; the full original text remains in
  the git history).  The living documents — `README.md`, `CHANGELOG.md`,
  `PROJECT_STATUS.md`, `COVERAGE.md`, `DEPENDENCY_GRAPH.md`, `LEDGER.md`,
  `SOURCE_LEDGER.md`, `MATHLIB_GAPS.md`, `AXIOMS.md`,
  `MINIMAL_CORE_BOUNDARY.md`, `SEMANTIC_GATE_SPECIFICATION.md`,
  `GLOBAL_SOURCE_TYPE_CENSUS.md`, `ARISTOTLE_SUMMARY.md` — are unchanged.
- **Debris removed.**  Downloaded source archives (`*.zip`, `*.tar.gz`, the
  three arXiv `*.gz` files), the generated `AUDIT/` directory (now git-ignored;
  it is rewritten by every build and by `scripts/run_semantic_gates.sh`), and
  the exploratory `RequestProject/Scratch/` tree (28 modules, imported by
  nothing outside itself, and already excluded from every gate and from the
  source-hygiene audit).
- **No mathematical content changed.**  No `.lean` file under
  `RequestProject/` outside `Scratch/` was modified; the whole project still
  builds (`lake build`, 8462 jobs, 0 errors) with no `sorry`/`admit`, and
  `scripts/run_semantic_gates.sh` still passes.

# `Hom(A,V)=0` becomes unconditional over a field — round M-CRYS 6R

- **A smooth scheme over a field is reduced.**  New module
  `RequestProject/Verified/SmoothOverFieldReduced.lean`:
  `VasiuICM.SmoothReduced.isReduced_of_isStandardSmooth`,
  `…isReduced_of_smooth`, `…isReduced_of_smooth_over_field`.  The pinned Mathlib
  has neither "smooth ⇒ reduced" nor any regular-local-ring theory, so the proof
  is the elementary one: after splitting the variables of a standard smooth
  presentation, `S` is *étale* over the polynomial ring in the non-relation
  variables, and an algebra étale over a domain embeds by flatness into its
  generic fibre, which is a finite product of finite separable field extensions.
- **`Γ(X,O_X)` is a field for a connected reduced scheme universally closed over
  a field.**  New module
  `RequestProject/Verified/ConnectedReducedGlobalSectionsField.lean`:
  `isField_of_isIntegral_of_trivialIdempotents` (an integral, reduced,
  nontrivial algebra over a field with only trivial idempotents is a field),
  `nontrivial_globalSections`, `eq_zero_or_one_of_isIdempotentElem` (a connected
  reduced scheme has no nontrivial idempotent global sections),
  `isField_globalSections_of_universallyClosed`, and
  `connectedSpace_of_connected_geometric_fibre`.
- **The integrality hypothesis is gone.**  In
  `RequestProject/Crystalline/AbelianConstancyProperFieldBase.lean` the derived
  instances `VasiuICM.AbelianSchemeCore.isReduced_carrier` and
  `…connectedSpace_carrier` come from the *actual* fields `smooth_hom` and
  `connected_fibres` of `AbelianSchemeCore`, and
  `…isIso_appTop`, `…properConstancyIntoVectorGroups_over_field`,
  `…abelianToLocallyFreeVectorGroupHomZero_over_field` and
  `Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field`
  no longer carry `[IsIntegral A.carrier]` (nor `ContractedProductQuotients`).
  The round-6M `CommGroupSchemeOver`-level theorems with integrality are kept
  unchanged; they remain more general in the group-scheme direction.
- **Hostile guards.**  New module
  `RequestProject/Audit/AbelianFieldIntegralityCompletionGuards.lean` fails the
  build if integrality (or any stand-in name) reappears in the caller-facing
  types, if the proof falls back on the integrality-based
  `AlgebraicGeometry.isField_of_universallyClosed`, if reducedness/connectedness
  stop being derived from `smooth_hom`/`connected_fibres`, if
  `AlgebraicGeometry.IsIntegral` or `IrreducibleSpace` appears anywhere in the
  cone (guarding against the **false** implication "connected + reduced ⇒
  irreducible"), or if any declaration acquires a nonstandard axiom.
- **Audit.**  `ABELIAN_FIELD_INTEGRALITY_COMPLETION_AUDIT.md` records the
  Mathlib coverage that decided Route B over Route A.
- **Scope.**  No claim about `StructureSheafConstancy` over a general base; no
  `H¹` machinery begun.  The only serious remaining input to the field-base
  universal vector extension is the `H¹`/Ext representability datum.

# Effective flat descent becomes a theorem — round M-CRYS 6Q

- **Effective flat descent for modules.**  New module
  `RequestProject/Verified/FlatModuleDescent.lean`:
  `VasiuICM.FlatDescent.DescentDatum` (a coaction `γ : N →ₗ[S] S ⊗[R] N` with
  the counit and cocycle laws — the module form of an fpqc descent datum along
  `Spec S → Spec R`), its descended module `DescentDatum.desc`, the actual
  equalizer `{n | γ n = 1 ⊗ₜ n}`, and `DescentDatum.equiv`: for `S` flat over
  `R` the canonical map `S ⊗[R] desc → N` is an isomorphism.  The pinned
  Mathlib records effectivity of module descent as a `TODO`.
- **Effective flat descent for commutative algebras.**  In the same module:
  `AlgebraDescentDatum`, `AlgebraDescentDatum.descAlg` (the equalizer is an
  `R`-subalgebra when the coaction is a ring map) and
  `AlgebraDescentDatum.algEquiv : S ⊗[R] descAlg ≃ₐ[S] C`; plus functoriality
  (`IsDescentHom`, `descAlgHom`, `descAlgHom_naturality`) and the cofree
  non-vacuity witnesses `cofree`, `cofreeAlg`.
- **Effectivity of fpqc descent for affine schemes over an affine base.**  New
  module `RequestProject/Crystalline/AffineEffectiveDescent.lean`:
  `descendedScheme`, `descendedHom` (with `IsAffineHom`), the actual
  base-change isomorphism `baseChangeIso : Spec S ×_{Spec R} Spec (descAlg) ≅
  Spec C` and `baseChangeIso_inv_fst` (it is an isomorphism over `Spec S`).
- **Hostile guards.**  New module
  `RequestProject/Audit/FlatDescentEffectivityGuards.lean` fails the build if
  the descent theorems stop being generic, if effectivity regains a faithful
  flatness hypothesis, if the descended object stops being the actual equalizer
  or the actual scheme, if effectivity is weakened to an existential, if the
  non-vacuity witnesses disappear, or if any declaration acquires a nonstandard
  axiom.
- **Repair.**  `RequestProject/Verified/FiniteProductLocalizationUnconditional.lean`
  had a failing `rw [this, AlgEquiv.commutes]` (the goal exposes
  `toRingEquiv.toRingHom` rather than the `AlgEquiv` coercion); fixed with an
  explicit `show`.
- **Honest scope.**  The round's target — the general contracted product
  `E ×^K V` by fpqc descent — is *not* reached; see
  `EFFECTIVE_FLAT_DESCENT_REPORT.md` for exactly which of its sections are
  delivered and which are blocked (effective affine descent over a *non-affine*
  base, and descent of affineness, Stacks 0246).

# Tame finite étale invariants become a theorem — this iteration

- **The invariants of a tame finite group action on an étale algebra are étale,
  over an arbitrary commutative base ring.**  New module
  `RequestProject/Verified/TameInvariantEtale.lean`:
  `VasiuICM.Verified.etale_fixedPoints_of_tame`.  This is the "standard invariant
  theory" input of §7 (Lemma `lem:free-quotient`, Proposition
  `prop:downward-descent`).
- **A subalgebra of an étale algebra over a field is étale.**  New module
  `RequestProject/Verified/TameFiniteEtaleInvariantFieldBase.lean`:
  `VasiuICM.Verified.etale_subalgebra_of_etale_over_field` and its fixed-point
  corollary `VasiuICM.Verified.etale_fixedPoints_of_etale_over_field` (no
  tameness or finiteness hypothesis needed over a field).
- **The Reynolds retraction over an arbitrary base.**  New module
  `RequestProject/Verified/TameInvariantRetract.lean`: `VasiuICM.Verified.reynolds`
  and the flatness/module-finiteness of `B^G`
  (`flat_fixedPoints_of_isUnit_card`, `finite_fixedPoints_of_isUnit_card`).
- **Invariants commute with arbitrary base change for a tame action.**  New module
  `RequestProject/Verified/TameInvariantBaseChange.lean`:
  `VasiuICM.Verified.baseChangeMap_injective` and
  `VasiuICM.Verified.range_baseChangeMap_eq_fixed`; packaged as an algebra
  isomorphism in `RequestProject/Verified/TameInvariantFieldFibre.lean`
  (`baseChangeEquivFixedPoints`), whence
  `VasiuICM.Verified.etale_baseChange_fixedPoints_over_field`: every field fibre of
  the invariant algebra is étale.
- **A fibrewise criterion for formal unramifiedness.**
  `VasiuICM.Verified.formallyUnramified_of_residueField_fibres`, used to pass from
  fibrewise étaleness to étaleness over the integral base.
- **`TameFiniteEtaleInvariantPackage` is discharged.**  New module
  `RequestProject/Verified/TameFiniteEtaleInvariantUnconditional.lean`:
  `VasiuICM.Verified.tameFiniteEtaleInvariantPackage`.
- **The source-derived completed local theorem loses its `Ftame` argument.**
  `RequestProject/Verified/SourceDerivedCompletedLocalTameFree.lean`:
  `sectioned_finite_twoGroup_completedCover_isEtale_tameFree`.
- **Hostile-audit guards.**  `RequestProject/Audit/TameInvariantEtaleGuards.lean`
  (and the earlier `RequestProject/Audit/TameFiniteEtaleInvariantFieldBaseGuards.lean`)
  fail the build if the integral theorem regains a `Field` hypothesis or the
  package, if the discharge acquires hypotheses, if the downstream theorem regains
  the package, or if any declaration of the round acquires a nonstandard axiom.  A
  nontrivial non-vacuity witness is included: the coordinate-swap action of
  `Equiv.Perm (Fin 2)` on the étale `ℚ`-algebra `Fin 2 → ℚ`.
- **Honest scope.**  `CompletedLocalSmoothnessCriterionPackage` and the
  crystalline-side gaps remain isolated inputs.  Target M is unchanged: open.

# Two isolated standard inputs become theorems — this iteration

- **The Cohen/Nakayama complete-local surjectivity input of equation (6.4),
  Proposition `prop:completed-local`, is now a theorem.**  New module
  `RequestProject/Verified/CompleteLocalNakayamaSurjectivity.lean`:
  `VasiuICM.CompleteLocal.surjective_of_residueField_of_cotangent` proves that a
  local homomorphism of Noetherian local rings, with complete source and
  separated target, surjective on residue fields and on cotangent spaces, is
  surjective (Nakayama for `m_S = m_R S`, then successive approximation in the
  complete source).  `VasiuICM.completeLocalTangentSurjectivityPackage`
  discharges the previously assumed package.
- **The completed-local bridges lose their `Cohen` argument.**  New module
  `RequestProject/Verified/CompletedLocalEquivUnconditional.lean` supplies the
  `Bridge.lean` wrappers (`completedLocal_equiv` and the cotangent, Lie-tangent,
  Kodaira–Spencer and two-tier comparison forms, plus the local formal
  smoothness conclusion) without the package hypothesis.
- **Localization commutes with invariants of a finite group action — now a
  theorem with no domain hypothesis.**  New module
  `RequestProject/Verified/LocalizedTameInvariantUnconditional.lean`:
  `VasiuICM.Verified.isInvariant_localizedAdjacentAction`, whence
  `VasiuICM.Verified.localizationTameInvariantPackage` discharges
  `LocalizationTameInvariantPackage`.  The earlier
  `isInvariant_localization` required `IsDomain B` and non-zero-divisor
  denominators; the new proof does not.
- **The source-derived completed local theorem loses its `Linv` argument.**
  `RequestProject/Verified/SourceDerivedCompletedLocalUnconditional.lean`:
  `sectioned_finite_twoGroup_completedCover_isEtale_unconditional`.
- **Hostile-audit guards.**  `RequestProject/Audit/CompleteLocalNakayamaGuards.lean`
  and `RequestProject/Audit/LocalizedTameInvariantGuards.lean` fail the build if
  either statement regains the package it replaced, if the unconditional
  wrappers stop going through the proved packages, if the localized invariance
  theorem falls back on the `IsDomain`-restricted result, if the non-vacuity
  witnesses disappear, or if any of these declarations acquires a nonstandard
  axiom.
- **Honest scope.**  `CompletedLocalSmoothnessCriterionPackage` and
  `TameFiniteEtaleInvariantPackage` remain isolated inputs, as do the
  crystalline-side gaps in `MATHLIB_GAPS.md`.  Target M is unchanged: open.
  Report: `COMPLETE_LOCAL_AND_LOCALIZED_INVARIANCE_REPORT.md`.

# M-CRYS 6P (pullback of a vector extension; the descent datum) — this iteration

- **The fibre product of commutative group schemes is constructed, not
  postulated.**  New modules
  `RequestProject/Crystalline/FibreProductGroupObject.lean` (categorical layer)
  and `RequestProject/Crystalline/GroupSchemeFibreProduct.lean`:
  `VasiuICM.CommGroupSchemeOver.fibProd` has carrier the actual scheme-theoretic
  `Limits.pullback` and a group structure obtained from representability of the
  functor of points, with actual homomorphism projections
  (`fibProdFst`, `fibProdSnd`), the actual universal property (`fibProdLift`,
  `fibProdLift_isMonHom`, `fibProd_hom_ext'`) and the base-change transfers
  `flat_fibProdFst`, `surjective_fibProdFst`, `lfp_fibProdFst`.
- **Item 2 of `CONTRACTED_PRODUCT_SPLIT_REPORT.md` §4 is supplied.**  New module
  `RequestProject/Crystalline/VectorExtensionPullback.lean`:
  `Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong` and
  `…VectorExtensionByGroup.pullbackAlong` build `f^*X` with total space
  `B ×_A E`, projection the actual first projection (an fppf cover, by base
  change — no new hypothesis), and the *same* kernel.  Companion API:
  `pullbackHom`, `pullbackHom_comp_proj`, `pullbackAlong_universal` (`∃!`).
- **Every vector extension is split, indeed trivial, after the base change along
  its own projection.**  `…VectorExtensionByGroup.diagonalSplitting`,
  `pullbackAlongProj_isSplit`, and the sharper
  `extClassLF_pullbackAlongProj` (the diagonal is a *homomorphic* splitting, so
  the class in `Ext(E, K)` is the trivial class).  Consequently
  `contractedProductQuotient_pullbackAlongProj` produces the
  contracted-product quotient together with its round-6E inputs for every
  `φ : K → V`, with no split hypothesis on `X`, and
  `vectorExtensionPushoutLF_pullbackAlongProj` produces the pushout extension.
- **`Ext(−, K)` is contravariant in the base, and item 3 of the §4 plan is
  supplied.**  `pullbackMap`, `isoByLF_pullbackAlong`, `extPullbackLF`;
  `pullbackCompHom`/`pullbackCompInv` with an actual two-sided inverse, giving
  `isoByLF_pullbackAlong_comp` (`(g ≫ f)^*X ≅ g^*(f^*X)`),
  `isoByLF_pullbackAlong_congr`, and `isoByLF_descentDatum`: the two pullbacks
  of `proj^*X` to `E ×_A E` are isomorphic as extensions with kernel `K`.  The
  unit and composition laws `extPullbackLF_id`, `extPullbackLF_comp` (with
  `isoByLF_pullbackAlong_id`) make `Ext(−, K)` an actual contravariant functor.
- **Honest scope.**  The general input `ContractedProductQuotients A` is *not*
  produced.  What is still missing is exactly effectivity of the descent datum
  (item 4: Stacks 0246 / 02L5), which the pinned Mathlib does not provide.
- **Hostile-audit guards.**
  `RequestProject/Audit/VectorExtensionPullbackGuards.lean`.
- Round report: `PULLBACK_VECTOR_EXTENSION_REPORT.md`.

# M-CRYS 6N (Stacks 02VM: the geometry, proved) — earlier iteration

- **The scheme-theoretic content of Stacks 02VM is a theorem.**  New module
  `RequestProject/Crystalline/FinitePresentationFppfLocalOnSource.lean`:
  `AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent`
  proves "local finite presentation is fppf local on the source" from a single
  statement of commutative algebra.  The proof is by affine charts (finite
  presentation is *not* a stalk-local condition, so the stalkwise route of
  round 6K for Stacks 02VL cannot be repeated): a chart `U` around a point above
  `x` has open image (`UniversallyOpen.of_flat`), one shrinks to a basic open
  `V ⊆ c '' U` and to `U' = U ⊓ c ⁻¹ᵁ V`, and `Γ(Q, V) → Γ(P, U')` is then
  faithfully flat by
  `Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine`.
- **The residual boundary is scheme-free.**
  `Va3.Dieudonne.Messing.FinitePresentationFaithfullyFlatTowerDescent` is the
  classical descent of finite presentation along a faithfully flat tower
  extension `A → B → C`; the pinned Mathlib proves only the *base-change* form
  (`Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat`).
  `Va3.Dieudonne.Messing.finitePresentation_of_bijective_tower` records a proved
  special case.
- **The project hypothesis is discharged from algebra alone**:
  `Va3.Dieudonne.Messing.locallyOfFinitePresentationIsFppfLocalOnSource_of_towerDescent`,
  and the general (non-split) packaging
  `Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_towerDescent` asks
  its caller for no scheme-level descent statement at all (Stacks 02VL is the
  round-6K theorem).  `ContractedProductQuotient.Inputs` is unchanged.
- **Hostile-audit guards.**
  `RequestProject/Audit/FinitePresentationFppfLocalOnSourceGuards.lean`.
- Round audit: `LFP_FPPF_LOCAL_ON_SOURCE_AUDIT.md`, which also records why the
  stalkwise route is impossible and what the pinned Mathlib does and does not
  contain.  Stacks 02VM is **not** claimed as an outright theorem: its algebraic
  layer remains a named hypothesis.

# M-CRYS 6M (`Γ(A, O_A) = K` over a field base) — earlier iteration

- **The constancy input is a theorem over a field base.**  New module
  `RequestProject/Crystalline/AbelianConstancyProperFieldBase.lean`:
  `AlgebraicGeometry.Scheme.isIso_appTop_of_section_of_isField` and
  `AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_section` prove
  `Γ(X, O_X) = K` for an integral scheme universally closed over `Spec K` with a
  `K`-rational point (Mathlib's `isField_of_universallyClosed` plus the section,
  which splits the map on global sections; a ring map out of a field is
  injective).  No algebraic closedness and no finite-type hypothesis is used.
- **Payoffs over a field base**, all unconditional in the geometric input:
  `VasiuICM.CommGroupSchemeOver.isIso_appTop_of_universallyClosed`,
  `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_universallyClosed`,
  `…abelianToLocallyFreeVectorGroupHomZero_of_universallyClosed`,
  `…isUniversal_of_extVecRepresentationLocallyFree_of_universallyClosed`,
  `…messingUniversalVectorExtensionExists_of_representability_over_field`,
  `VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field`,
  `VasiuICM.AbelianSchemeCore.abelianToLocallyFreeVectorGroupHomZero_over_field`
  and
  `Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field`
  (over a field base the relative-`H¹` datum alone yields `E(A)`).
- **Both formulations of the input are discharged over a field base.**
  `Va3.Dieudonne.Messing.structureSheafConstancy_of_universallyClosed` proves the
  general-base hypothesis `StructureSheafConstancy A` (`f_*O_A = O_S` on affine
  opens) over `Spec K`, whose only opens are `⊥` and `⊤`.
- **Hostile-audit guards.**
  `RequestProject/Audit/AbelianConstancyProperFieldBaseGuards.lean`.
- Round report: `ABELIAN_CONSTANCY_FIELD_BASE_REPORT.md`.  Integrality of the
  total space and universal closedness remain explicit hypotheses; over a
  general base `f_*O_A = O_S` (`StructureSheafConstancy`) is untouched, as are
  the representability boundary, the general non-split effectivity input and
  Stacks 02VM.

# M-CRYS 6L (the split locus needs no descent hypothesis) — earlier iteration

- **`ContractedProductQuotient.Inputs` reduced to its minimal form.**  It is now
  exactly the two properties of the descended projection that
  `MessingVectorExtension` requires (`proj_flat`, `proj_lfp`).  The round-6E
  formulation survives as `ContractedProductQuotient.Inputs.of_fppfLocalOnSource`
  (both fppf-local-on-source facts assumed) and, with Stacks 02VL discharged by
  round 6K, as `ContractedProductQuotient.Inputs.of_lfpLocalOnSource` (only
  Stacks 02VM assumed).
- **The split contracted product is computed.**
  `VectorExtensionByGroup.Splitting.projQ_eq` shows that the descended projection
  of the split contracted product is the actual first projection
  `A ×_S V → A`, so it is a base change of `V → S`; hence
  `VectorExtensionByGroup.Splitting.inputs` holds with no hypotheses beyond the
  splitting.  (The identification previously lived downstream in
  `SplitVectorExtensionsPushout.lean`; it was moved to the file where the split
  quotient is constructed, and the duplicate removed.)
- **The three split-locus theorems are unconditional.**
  `contractedProductQuotients_of_split`,
  `vectorExtensionPushoutRepresentabilityLocallyFree_of_split` and
  `vectorExtensionPushoutRepresentability_of_split` now assume splitness alone;
  neither Stacks 02VL nor Stacks 02VM appears in their statements or in their
  dependency closures.  The round-6K corollaries `…_of_split_of_lfpLocal` became
  duplicates carrying an unused hypothesis and were deleted, with a note left in
  `RequestProject/Crystalline/FlatFppfLocalOnSource.lean`.
- **Hostile-audit guards.**
  `RequestProject/Audit/SplitLocusUnconditionalGuards.lean` (including a
  dependency-closure walk); `FlatFppfLocalOnSourceGuards.lean` retargeted.
- Round report: `SPLIT_LOCUS_UNCONDITIONAL_REPORT.md`.  Stacks 02VM remains open,
  and is now only needed for the general, non-split contracted product.

# M-CRYS 6K (Stacks 02VL proved) — earlier iteration

- **Flatness is fppf local on the source, proved.**
  New module `RequestProject/Crystalline/FlatFppfLocalOnSource.lean`:
  `Module.Flat.of_faithfullyFlat_scalarTower` (descent of flatness along a
  faithfully flat tower), `RingHom.Flat.of_comp_of_faithfullyFlat`, and the
  scheme-theoretic `AlgebraicGeometry.Flat.of_comp_of_surjective`
  (`Flat c → Surjective c → Flat (c ≫ g) → Flat g`, without any finite
  presentation hypothesis), proved stalkwise.
- **The project hypothesis is discharged.**
  `Va3.Dieudonne.Messing.flatIsFppfLocalOnSource` proves the hypothesis carried by
  rounds 6E–6H-2, and the three split-locus theorems were restated as
  `contractedProductQuotients_of_split_of_lfpLocal`,
  `vectorExtensionPushoutRepresentabilityLocallyFree_of_split_of_lfpLocal` and
  `vectorExtensionPushoutRepresentability_of_split_of_lfpLocal`, taking only the
  Stacks 02VM hypothesis besides splitness.  (Round 6L removed that hypothesis
  too and deleted these three corollaries as duplicates.)
- **Hostile-audit guards.**
  `RequestProject/Audit/FlatFppfLocalOnSourceGuards.lean`.
- Round report: `FLAT_FPPF_LOCAL_ON_SOURCE_REPORT.md`.  Stacks 02VM remains open.

# M-CRYS 6I (`Hom(A, V) = 0` from `f_*O_A = O_S`) — this iteration, earlier round

- **Vector groups are affine over the base.**
  `VasiuICM.IsVectorGroup.isAffineHom` and `VasiuICM.IsVectorGroupLocally.isAffineHom`
  (new module `RequestProject/Crystalline/AbelianConstancyAffineBase.lean`), whence
  `Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isAffine_carrier`: over an affine
  base the total space of a finite locally free vector group is an affine scheme.
- **The elementary constancy lemma.**
  `AlgebraicGeometry.Scheme.eq_comp_of_isIso_appTop`: if `f : X ⟶ Z` has a section
  `e` and is an isomorphism on global sections, then every morphism `h : X ⟶ Y`
  into an affine scheme satisfies `h = f ≫ e ≫ h`.
- **Constancy over an affine base.**
  `properConstancyIntoVectorGroups_of_isIso_appTop` proves the round-6F geometric
  input `ProperConstancyIntoVectorGroups A` from `IsIso (A.hom.appTop)`, hence
  `abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop` (`Hom(A, V) = 0`),
  Messing's universal property and the existence statement.
- **Constancy over an arbitrary base.**
  New module `RequestProject/Crystalline/AbelianConstancyStructureSheaf.lean`
  states `f_*O_A = O_S` on affine opens as
  `StructureSheafConstancy A : ∀ U, IsAffineOpen U → IsIso (A.hom.appLE U (A.hom ⁻¹ᵁ U) le_rfl)`
  and proves `properConstancyIntoVectorGroups_of_structureSheafConstancy`,
  `abelianToLocallyFreeVectorGroupHomZero_of_structureSheafConstancy`,
  `isUniversal_of_extVecRepresentationLocallyFree_of_structureSheafConstancy` and
  `messingUniversalVectorExtensionExists_of_representability_of_structureSheafConstancy`
  over an arbitrary base scheme, together with the coherence lemma
  `isIso_appTop_of_structureSheafConstancy` and non-vacuity witnesses.
- **Hostile-audit guards.**
  `RequestProject/Audit/AbelianConstancyGuards.lean` checks that the hypothesis is
  not conclusion-equivalent, that the cone carries no forbidden dependency, that
  the proofs really go through the core lemma and the affineness of vector groups,
  that the non-vacuity witnesses exist, and that only
  `propext`, `Classical.choice`, `Quot.sound` are used.
- Round report: `ABELIAN_CONSTANCY_HOM_ZERO_REPORT.md`.  The cohomological theorem
  `f_*O_A = O_S` itself, the representability boundary, the general (non-split)
  effectivity input, Stacks 02VL/02VM and round 6J remain open.

# M-CRYS 6H-2 (pushouts on the split locus; triviality criterion)

- **The split locus discharges the pushout boundaries.**
  New module `RequestProject/Crystalline/SplitVectorExtensionsPushout.lean`.
  `Va3.Dieudonne.Messing.SplitVectorExtensions A` names the hypothesis that every
  vector extension of `A` by a finite locally free vector group admits a bare
  scheme-theoretic section.  From it,
  `contractedProductQuotients_of_split` gives the round-6E input
  `ContractedProductQuotients A`,
  `vectorExtensionPushoutRepresentabilityLocallyFree_of_split` gives the round-6D
  pushout boundary, and `vectorExtensionPushoutRepresentability_of_split` gives
  the round-6C finite-free boundary — modulo only the two general
  fppf-local-on-source facts of Stacks 02VL/02VM already carried by round 6E.
- **The split locus is stable under pushout.**
  `VectorExtensionByGroup.Splitting.projQ_eq` proves that the descended
  projection of the split contracted product is the actual first projection
  `A ×_S V → A`, whence `Splitting.extensionSplitting`: the contracted product of
  a split extension is again split, by the zero section `a ↦ (a, 0)`.
- **Homomorphic splittings and the zero class of `Ext(A, K)`.**
  `VectorExtensionByGroup.HomSplitting` is a splitting whose section is a
  homomorphism of group schemes.  Its comparison morphism
  `toIso : A ×_S K ⟶ E`, `(a, k) ↦ s(a) + i(k)`, is proved to be an isomorphism
  of extensions with the explicit inverse `e ↦ (proj e, e − s(proj e))`, whence
  `extClassLF_eq_trivial_iff_nonempty_homSplitting`: an extension has the zero
  class in `Ext(A, K)` if and only if it admits a homomorphic splitting.
  `splitVectorExtensions_of_extClassLF_trivial` records that triviality of all
  classes implies the split-locus hypothesis (the converse is not claimed).
- **Hostile-audit guards.**
  `RequestProject/Audit/SplitVectorExtensionsPushoutGuards.lean` checks against
  the environment that the triviality criterion does not depend on the
  contracted product, on the round-6E input, or on the fppf-local-on-source
  statements; that the split-locus pushout theorem really goes through the
  round-6H construction; and that the headline cone uses only `propext`,
  `Classical.choice`, `Quot.sound`.
- Round report: `SPLIT_LOCUS_PUSHOUT_REPORT.md`.  The general (non-split) case,
  and rounds 6I and 6J, remain open.

# M-CRYS 6H (the contracted-product quotient on the split locus) — this iteration

- **Vector groups are affine, flat, faithfully flat and fppf over the base.**
  New module `RequestProject/Crystalline/VectorGroupFlatCover.lean`.
  `AlgebraicGeometry.AffineSpace.instFlatOverBase` proves that `𝔸(n; S) → S` is
  flat (absent from the pinned Mathlib), and
  `VasiuICM.IsVectorGroupLocally.isAffineHom_hom`, `.flat_hom`,
  `.surjective_hom`, `.locallyOfFinitePresentation_hom` transfer this to every
  locally vectorial group scheme.  Hence
  `Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isOverCover_snd`: the projection
  `K ×_S W → W` is an actual affine faithfully flat cover of `Over S`.
- **The contracted product of a split vector extension is constructed.**
  New module `RequestProject/Crystalline/ContractedProductSplit.lean`.  For a
  `Splitting` — a bare scheme-theoretic section of `E → A` —
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.contractedProductQuotient`
  discharges the isolated round-6E input `ContractedProductQuotient X φ`
  unconditionally: the quotient is the actual scheme `A ×_S V`, the quotient
  morphism `q(e, v) = (proj e, v + φ(e - s(proj e)))` is constructed, its
  invariance and torsor property are proved from the torsor-difference API, and
  the cover clause is proved from the actual trivialisation
  `E ×_S V ≅ K ×_S (A ×_S V)` (`isIso_chart`) together with the flatness results
  above.  `Splitting.inputs` reduces the round-6E `Inputs` to the two general
  Stacks 02VL/02VM facts alone.
- **The trivial extension.**
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension` is the actual
  extension `0 → K → A ×_S K → A → 0` with full Messing fppf-exactness data and
  the kernel universal property proved; `trivialExtension.splitting` is its
  splitting, so the split hypothesis is satisfiable and the construction is not
  vacuous.
- **Uniqueness of the contracted product.**
  `Va3.Dieudonne.Messing.ContractedProductQuotient.compare` / `iso`: any two
  quotients of the same prequotient are canonically isomorphic over it; hence
  `Splitting.isoTrivialQuotient`, for a split extension *every*
  contracted-product quotient is canonically `A ×_S V`.
- **Guards and report.**
  `RequestProject/Audit/ContractedProductSplitGuards.lean` (seven guards,
  including a forbidden-dependency check that no effectivity or
  fppf-local-on-source input enters the cone, and an axiom check);
  `CONTRACTED_PRODUCT_SPLIT_REPORT.md`, with an explicit honest scope statement:
  the general (non-split) effectivity input is **not** discharged.

# M-CRYS 6G-R (base-change repair, finite projective modules, source hygiene) — previous iteration

- **The hidden `sorry` is gone.**  `RequestProject/Crystalline/ModuleVectorGroupBaseChange.lean`
  carried a real `sorry` in `gammaOver_restrictBase` and, in fact, three further
  elaboration errors, so it had never compiled.  The file is rewritten and now
  compiles standalone with no error and no warning;
  `gammaOver_restrictBase` is proved from the actual definitions of `gammaOver`,
  `restrictBase`, `specAlg` and `Spec.map`.  No axiom and no
  conclusion-carrying helper was introduced.
- **The advertised base-change theorem is constructed.**
  `VasiuICM.ModuleVectorGroup.baseChangeIsoModule` is the actual
  `GroupSchemeIsoOver` `V(M) ×_{Spec R} Spec R' ≅ V(M')` for an actual base
  change `jm : M → M'`: an actual morphism `baseChangeOverHom`, an actual
  inverse `baseChangeOverInv`, both composite identities, and the group-law
  compatibility `isMonHom_baseChangeOverHom`.  Also
  `VasiuICM.isVectorGroup_baseChange_moduleVectorGroup`.
- **Localization.**  New module
  `RequestProject/Crystalline/ModuleVectorGroupProjective.lean` §1:
  `awayRing`, `awayModule`, `isBaseChange_awayModule`, and the actual
  group-scheme isomorphism
  `VasiuICM.ModuleVectorGroup.localizationIsoModule : V(M)_{R_f} ≅ V(M_f)`,
  with `isVectorGroup_baseChange_away`.
- **`V(M)` is locally a vector group for finite projective `M`.**
  `exists_spanning_family_free_localizations` produces a finite family spanning
  the unit ideal on whose basic opens the localized module is finite free
  (via `Module.finitePresentation_of_projective`, `Module.freeLocus_eq_univ_iff`
  and `Module.FinitePresentation.exists_free_localizedModule_powers`), and
  `VasiuICM.isVectorGroupLocally_moduleVectorGroup` follows.  No global basis.
- **The actual locally free object.**
  `VasiuICM.locallyFreeVectorGroupOfFiniteProjective` is a
  `LocallyFreeVectorGroup (Spec R)`; `locallyFreeVectorGroupOfFinFree_eq` and
  `locallyFreeVectorGroupOfBasis_eq` show the earlier constructors are
  definitional specializations.
- **The corrected source-facing `H¹` datum.**  New module
  `RequestProject/Crystalline/AbelianExtVecH1ProjectiveModule.lean`:
  `Va3.Dieudonne.Messing.RelativeH1ProjectiveModuleDatum`, whose representing
  module is finitely generated projective and whose representing object is the
  constructed `V(N) = Spec Sym_R(N)`, with `K`, `universalExtension`,
  `extVecRepresentationLocallyFree`,
  `mazurMessingRepresentabilityTheoremLocallyFree'`,
  `isUniversal_universalExtension` and the abelian bridge
  `abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule` reproved.
  The free-module datum survives only as
  `RelativeH1FreeModuleDatum.toProjectiveDatum`.
- **Repository-wide source hygiene, failing closed.**  New
  `scripts/check_source_hygiene.py` (with `--selftest`), wired into
  `scripts/run_semantic_gates.sh` and writing `AUDIT/source_hygiene.txt`:
  comment/string-aware detection of genuine `sorry`, `admit`, `axiom`,
  `unsafe`, `native_decide`, `@[implemented_by]` in *every* RequestProject
  module, imported or not; plus an audit of `Main declarations` documentation
  advertising declarations that do not exist.  The gate runner now also performs
  a full `lake build`, so an orphan module can no longer escape compilation.
- **Guards.**  `RequestProject/Audit/ModuleVectorGroupProjectiveGuards.lean`.
- Report: `MODULE_VECTOR_GROUP_PROJECTIVE_REPORT.md`.

# M-CRYS 6F (short five, descent of differences) — eliminating the blanket rigidity hypothesis (this iteration)

- **The short five lemma is proved, not assumed.**  New module
  `RequestProject/Crystalline/VectorExtensionShortFive.lean`:
  `VectorExtensionByGroup.isOverCoverFppf_proj`, `isIso_of_isMorphismOverLF_id`
  and `extensionShortFiveLemmaLocallyFree`, which discharges the round-6D
  boundary `ExtensionShortFiveLemmaLocallyFree A` **unconditionally**.  The
  argument is the requested torsor/fppf one: trivialise both `V`-torsors over
  the cover `Z.E ×_A Y.E → Z.E`, write down the actual inverse with the round-6E
  torsor difference, and descend `IsIso` with Mathlib's fppf descent of
  isomorphisms.  See `EXTENSION_SHORT_FIVE_LEMMA_REPORT.md`.
- **fppf descent of morphisms without affineness.**  New modules
  `RequestProject/Verified/FppfMorphismDescent.lean`
  (`exists_affine_refinement_of_fppf`, `exists_descent_of_fppf_of_isAffine`,
  `exists_descent_of_fppf`) and
  `RequestProject/Crystalline/OverSchemeFppfDescent.lean`
  (`VasiuICM.IsOverCoverFppf` with `epi`, `eq_of_comp_eq`, `descend`,
  `baseChange`, `comp`).  This is what allows the quotient map `E → A` of a
  Messing extension — which carries flatness, surjectivity and local finite
  presentation, but no affineness or quasi-compactness — to be used as a descent
  cover.  No new hypothesis was added anywhere to obtain it.
- **From an arbitrary extension morphism to the classifying map.**  In the new
  module `RequestProject/Crystalline/VectorExtensionDifferenceDescent.lean`:
  `isoByLF_pushout_of_hom` and `extVecMapLF_kerVectorGroupHomLF` show that any
  morphism `f : U → Z` of extensions over `A` identifies `Z` with the pushout of
  `U` along the induced kernel map `φ_f`, via the pushout universal property and
  the now-proved short five lemma.
- **Equality of kernel maps from injectivity, not from rigidity.**
  `kerVectorGroupHomLF_eq_of_extVecRepresentationLocallyFree`: for `f, g : U → Z`
  out of a representing extension, `[φ_{f*}U] = [Z] = [φ_{g*}U]`, and the actual
  injectivity half of `ExtVecRepresentationLocallyFree` gives `φ_f = φ_g`.
- **The difference morphism is constructed.**  `diffHom` is the actual torsor
  difference of the two points `f, g` of `Z.E`, obtained from the group law of
  the target and the kernel universal property (`mul_diffHom_comp_inclK`,
  `isMonHom_diffHom`); `inclK_comp_diffHom` proves `d ∘ i_K = 0` once the kernel
  maps agree.  No pointwise informal subtraction is used.
- **Difference descent through the actual quotient.**
  `descendHom_of_trivial_on_kernel` : a homomorphism `d : E → V` with
  `i_K ≫ d = 0` descends **uniquely** through the actual fppf projection
  `E → A`, giving `descendedHom` with `proj ≫ dbar = d` and
  `isMonHom_descendedHom`.  Invariance on `E ×_A E` is the round-6E torsor
  difference; the descent is the new fppf morphism descent.
- **The blanket rigidity hypothesis is eliminated.**
  `hom_unique_of_extVecRepresentationLocallyFree` and
  `isUniversal_of_extVecRepresentationLocallyFree'` derive Messing's universal
  property from pushout existence, representability and `Hom(A, V) = 0` alone.
  `VectorExtensionHomRigidityLocallyFree` and `LocallyFreeVectorGroupsAreFree`
  occur nowhere in the corrected cone (mechanically checked).
- **The residual classical input is minimal and group-free.**
  `AbelianToLocallyFreeVectorGroupHomZero A` (`Hom(A, V) = 0` for the actual `A`
  and the actual locally free vector groups) is further reduced, in the new
  module `RequestProject/Crystalline/AbelianHomVectorGroupZero.lean`, to the
  purely geometric `ProperConstancyIntoVectorGroups A` (every `S`-morphism
  `A → V` factors through the base) by
  `abelianToLocallyFreeVectorGroupHomZero_of_constancy` — constancy plus the
  identity section gives zero.  Verdict of §9 of the brief: **Case B**; see
  `ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md` and
  `M_CRYS_6F_TRICHOTOMY_VERDICT.md`.  No coherent cohomology and no `R¹f_*O_A`
  was started.
- **Corrected boundary and converse.**
  `MazurMessingRepresentabilityTheoremLocallyFree'` states only the remaining
  classical existence mathematics (a locally free `K` and an extension `U`
  representing `V ↦ Ext(A, V)`), with no rigidity clause, and
  `MazurMessingRepresentabilityTheoremLocallyFree.to_6F` shows nothing is lost.
  The payoffs are
  `messingUniversalVectorExtensionExists_of_representabilityLocallyFree'` and
  `messingUniversalVectorExtensionExists_of_representability_of_constancy`.  The
  converse `extVecRepresentationLocallyFree_of_isUniversal'` now needs only the
  pushout hypothesis (its short five input is discharged), and
  `isUniversal_iff_extVecRepresentationLocallyFree` packages both directions
  with clearly separated dependency closures.
- **New guards** `RequestProject/Audit/VectorExtensionDifferenceDescentGuards.lean`:
  reject `VectorExtensionHomRigidityLocallyFree`, `hom_unique_of_rigidityLF`,
  the round-6D rigidity-consuming theorems, `LocallyFreeVectorGroupsAreFree`,
  dual-abelian candidate data, `Hom`-into-Witt and `ω_{A^∨}` from the corrected
  cone; require the residual boundary statements to mention no extension at all;
  require the corrected forward theorem to mention universality exactly once (in
  its conclusion); require the difference descent to use the actual
  `VectorExtensionByGroup.proj`, the actual `inclK` and the actual fppf descent;
  and check that every headline theorem depends on no axiom beyond `propext`,
  `Classical.choice`, `Quot.sound`.
- `RequestProject/MinimalCore.lean` untouched; no `sorry`, no new `axiom`, no
  `unsafe`, `native_decide` or `@[implemented_by]`.

# M-CRYS 6E (contracted product) — constructing the locally-free pushout (this iteration)

- **The pushout `E ×^K V` is constructed, not assumed.**  New modules:
  `RequestProject/Crystalline/OverSchemeDescent.lean`
  (`VasiuICM.IsOverCover`: affine + flat + surjective morphisms of `Over S`,
  with `epi`, `eq_of_comp_eq`, `descend`, `baseChange`, `comp`, `tensor`,
  `id`, all built on the repository's general-target fpqc morphism descent),
  `RequestProject/Crystalline/VectorExtensionContractedProduct.lean`
  (`inclK`, `existsUnique_liftKer`, the torsor difference `torsorDiff` with
  additivity, the comparison isomorphism `E ×_A E ≅ K ×_S E`, the `V`-valued
  cocycle `cocycleV` with the cocycle identity **proved** from additivity and
  the homomorphism property of `φ`, the prequotient `E ×_S V` and the
  antidiagonal action `actPt` with `actPt_one`, `actPt_actPt`,
  `actPt_eq_self_iff` (freeness), `actPt_comp_projA`), and
  `RequestProject/Crystalline/VectorExtensionContractedProductDescent.lean`
  (descended `mulQ`, `oneQ`, `invQ`, `monObj`, `grpObj`, `isCommMonObj`,
  `group : CommGroupSchemeOver S`; `projQ`, `inclV`, `u`, all homomorphisms;
  the kernel identification `existsUnique_liftV`; the packaged
  `extension : VectorExtensionByGroup A V`; and
  `isExtensionPushoutLF_u : IsExtensionPushoutLF φ X (D.extension I) D.u`).
- **The 6D boundary is discharged from an isolated effectivity input**:
  `vectorExtensionPushoutRepresentabilityLocallyFree (hQ : ContractedProductQuotients A) :
  VectorExtensionPushoutRepresentabilityLocallyFree A`, reconnected to the
  unchanged public API by `extVecMapLF_extClassLF_contractedProduct` and
  `extVecRepresentationLocallyFree_contractedProduct`, and specialized to the
  finite-free theory by `vectorExtensionPushoutRepresentability_of_contractedProduct`
  (no second geometric construction for free vector groups).
- **Honest scope**: the boundary is *reduced*, not removed.  The remaining
  input is `ContractedProductQuotients A` — existence of the quotient scheme of
  `E ×_S V` by the free antidiagonal `K`-action, as an affine faithfully flat
  cover — plus the two general Stacks 02VL/02VM fppf-local-on-source facts
  carried in `ContractedProductQuotient.Inputs`.  Both are stated about the
  cover only; guard 2 fails the build if either ever mentions the pushout.
- **New audit** `VECTOR_EXTENSION_CONTRACTED_PRODUCT_AUDIT.md`: what existing
  infrastructure is reusable (general-target fpqc morphism descent, the
  `Over S` group-object layer, the 6D extension API), what is finite-constant-group
  only and therefore unusable here (`AffineFiniteGroupQuotient`,
  `FpqcFiniteGroupTorsor`, `GlobalFpqcTorsorQuotient`, …), the smallest missing
  theorem, and the implementation route.
- **New guards** `RequestProject/Audit/VectorExtensionContractedProductGuards.lean`:
  the eight hostile-audit conditions of the round — no
  `LocallyFreeVectorGroupsAreFree`; the geometric input does not mention the
  pushout; no finite-group quotient theorem in the dependency closure; the
  output is an actual `Scheme` with an actual `GrpObj`; the group law is
  constructed; the kernel is identified with `V` (`ker = V.toGroup` on the
  nose); the deliverable is `IsExtensionPushoutLF`; no dual-abelian / Picard /
  `Hom`-into-Witt / `ω_{A^∨}` material; and no axiom beyond `propext`,
  `Classical.choice`, `Quot.sound`.
- `RequestProject/MinimalCore.lean` untouched; no `sorry`, no new `axiom`, no
  `unsafe`, `native_decide` or `@[implemented_by]`.

# M-CRYS 6D (locally free category) — replacing the finite-free classifier (this iteration)

*Naming note: the entry below with the same round number covers the earlier
`Linear…` layer (vector groups with their `O_S`-module structure).  The present
entry is the round described in the current brief: it repairs the **index
category** of the group-scheme-level classification of round 6C.*

- **Correction A executed.**  Round 6C indexed `Ext(A, −)` by the finite *free*
  vector groups `V(O_S^n)` and bridged the gap to Messing's finite *locally
  free* category with `LocallyFreeVectorGroupsAreFree S`, which is false over a
  general base.  That bridge is **removed** from the source-facing path, not
  proved.
- **New module** `RequestProject/Crystalline/LocallyFreeVectorExtensionClassification.lean`:
  the actual source category `LocallyFreeVectorGroup` (a `CommGroupSchemeOver`
  with an actual `IsVectorGroupLocally` proof) with actual morphisms
  `GroupSchemeHomOver`; `VectorExtensionByGroup A K` (a Messing extension plus an
  actual isomorphism of its kernel with `K`); `IsMorphismOverLF`, `IsoByLF`,
  `extensionSetoidLF`, `ExtVecClassLF`; the pushout `IsExtensionPushoutLF` with
  **proved** identity, pasting, uniqueness and representative-independence; the
  isolated boundary `VectorExtensionPushoutRepresentabilityLocallyFree`; the
  classifying functor `extVecMapLF` with proved `extVecMapLF_id` /
  `extVecMapLF_comp`; `ExtVecRepresentationLocallyFree` and both directions of
  its equivalence with Messing's universal property
  (`extVecRepresentationLocallyFree_of_isUniversal`,
  `isUniversal_of_extVecRepresentationLocallyFree`, the latter with **no**
  global-freeness hypothesis, via `MessingVectorExtension.toByGroup`);
  the corrected `MazurMessingRepresentabilityTheoremLocallyFree` and its proved
  payoff `messingUniversalVectorExtensionExists_of_representabilityLocallyFree`.
- **Corrected abelian bridge** in
  `RequestProject/Crystalline/AbelianVectorExtensionRepresentability.lean`:
  `abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree`
  (no `LocallyFreeVectorGroupsAreFree`), and the converse
  `vectorExtensionFunctorRepresentedByLocallyFree_of_abelianUVE`, which no longer
  needs an identification of `ker E(A)` with a free vector group.  The round-6C
  bridge is kept, clearly marked as superseded.
- **Round 6C retained as a specialization**: `freeLocallyFreeVectorGroup`,
  `VectorExtensionBy.toByGroup` / `VectorExtensionByGroup.toFinFree`,
  `isMorphismOverLF_iff_isMorphismOver`, `isoByLF_iff_isoBy`,
  `extClassEquivLF`, `extClassToLF_extVecMap`,
  `VectorExtensionPushoutRepresentabilityLocallyFree.toFinFree`,
  `ExtensionShortFiveLemmaLocallyFree.toFinFree`,
  `VectorExtensionHomRigidityLocallyFree.toFinFree`,
  `extVecRepresentation_of_locallyFree`.
- **New guards** `RequestProject/Audit/LocallyFreeVectorExtensionGuards.lean`:
  the corrected path may mention `LocallyFreeVectorGroupsAreFree` neither in its
  types nor in its dependency closure; the corrected representability statement
  must quantify over actual `IsVectorGroupLocally` objects; the finite free
  category may not be relabelled as the full one; `extVecMapLF` must keep taking
  the pushout hypothesis; no dual-abelian / `Hom`-into-Witt / `ω_{A^∨}` material
  in the closure.
- **Retractions**: `VECTOR_EXTENSION_REPRESENTABILITY_REPORT.md` §14 withdraws
  the claim that the exact final existence theorem is
  `LocallyFreeVectorGroupsAreFree` + the finite-free representability theorem,
  and records that the pushout to be built is the contracted product `E ×^K V`
  and that `Hom(E,V) = 0` is not yet known to be the minimal uniqueness input.
- **Source guard repaired at the root** (`scripts/check_messing_carrier_fidelity.sh`,
  check M3): the "no instance produces a `MessingVectorExtension`" check matched
  the *binders* of a declaration, so it fired on the round-6C instance
  `MessingVectorExtension.isMonHom_kerMap` (whose conclusion is `IsMonHom …`).
  The check now strips binder groups and inspects the conclusion; it was
  verified still to fire on a genuine hostile instance whose result type is a
  `MessingVectorExtension`.
- Report: `LOCALLY_FREE_VECTOR_EXTENSION_CLASSIFICATION_REPORT.md`.

# M-CRYS 6D — the classification in the source-correct (linear) category

- **Whole-project build repaired.**  The semantic gate G2 required the
  registered trivial-model certificate
  `Moonenv.TrivialModel.trivialModel_derivedCentre_endpoint` to invoke
  `VasiuICM.DerivedCentreGeometry.vasiu_lemma_3_1_6` in its elaborated value;
  the certificate now applies the endpoint directly to the represented model
  instead of citing the packaged `RepresentedModel.endpoint`.  Two unused
  binders in `RequestProject/Audit/TrivialMoonenModel.lean` were also removed.
  `lake build` now completes with `semantic gates: 0 violations`.
- **New module** `RequestProject/Crystalline/LinearVectorExtensionRepresentability.lean`
  (§§12–14 of the round): the hostile tests of the source-correct category
  (`linear_representing_kernels_iso`, `linear_isIso_of_pushout_represents`,
  `subsingleton_linearVectorGroupHom_of_isEmpty`,
  `linearExtVecClass_subsingleton_of_empty_representing_kernel`); the remaining
  classical theorem `MazurMessingLinearRepresentabilityTheorem` with the proved
  payoff `linearMessingUniversalVectorExtensionExists_of_representability` and
  the converse `linearVectorExtensionFunctorRepresentedBy_of_universal`; and
  the comparison with the group-only boundary of rounds 6A/6B — the two
  isolated statements `MessingVectorExtensionsAreLinear`,
  `KernelMapsOfLinearExtensionsAreLinear`, the proved
  `isUniversalMessingVectorExtension_of_linear`, and the derived
  `messingUniversalVectorExtensionExists_of_linearRepresentability` /
  `abelianSchemeUniversalVectorExtensionExists_of_linearRepresentability`.
- **An unconditional case of the pushout boundary** (§15 of the round, same new
  module): `linTransport`, `isLinearExtensionPushout_linTransport` (the pushout
  along a linear *isomorphism* of vector groups exists, proved with no
  hypothesis), `linExtClassTransport` and `linExtClassTransport_bijective`
  (linearly isomorphic vector groups classify the same extensions).
- **New guards** `RequestProject/Audit/LinearVectorExtensionGuards.lean`: the
  kernel identifications must stay linear, the classifying functor must keep
  quantifying over linear maps and must keep taking the pushout hypothesis, the
  Frobenius separation must stay in the environment, the passage to the
  group-only boundary must keep all four hypotheses, and no dual-abelian,
  `Hom`-into-Witt or `ω_{A^∨}` material may enter the dependency closure.
- Report: `LINEAR_VECTOR_EXTENSION_CLASSIFICATION_REPORT.md`.

# M-CRYS 6C — vector-extension classification functor and representability

- **New module** `RequestProject/Crystalline/VectorExtensionClassification.lean`:
  the vector-group category `vectorGroupOn` / `VectorGroupHom` (finite free
  modules, actual group-scheme homomorphisms); `VectorExtensionBy A n`
  (a Messing extension with an actual isomorphism identifying its kernel with
  `V(O_S^n)`); morphisms of extensions over a linear map (`IsMorphismOver`),
  the groupoid `IsoBy` and the actual quotient `ExtVecClass A n`; the pushout
  `IsExtensionPushout` with proved identity, pasting, uniqueness and
  representative-independence; the classifying functor `extVecMap` with proved
  `extVecMap_id` and `extVecMap_comp`; representability
  (`ExtVecRepresentation`, `VectorExtensionFunctorRepresentedBy`) and **both**
  directions of its equivalence with Messing's universal property
  (`extVecRepresentation_of_isUniversal`,
  `isUniversal_of_extVecRepresentation`, via the proved bridge
  `hom_unique_of_rigidity`).
- **Isolated boundaries** (none assumed): `VectorExtensionPushoutRepresentability`
  (the missing quotient of a scheme by a vector-group action),
  `ExtensionShortFiveLemma`, `VectorExtensionHomRigidity`, and the pre-existing
  `LocallyFreeVectorGroupsAreFree`.
- **Sharper remaining theorem**: `MazurMessingRepresentabilityTheorem`, from
  which `messingUniversalVectorExtensionExists_of_representability` and
  `abelianSchemeUniversalVectorExtensionExists_of_representability`
  (`RequestProject/Crystalline/AbelianVectorExtensionRepresentability.lean`)
  derive the round-6B existence boundary.
- **Hostile tests** (§12 of the round): `representing_kernels_iso`,
  `isIso_of_pushout_represents`,
  `extVecClass_subsingleton_of_empty_representing_kernel`; plus
  `RequestProject/Audit/VectorExtensionRepresentabilityGuards.lean`, whose
  textual, dependency-closure and arity guards keep dual-abelian data, the
  quarantined `Hom`-into-Witt candidate and the optional `ω_{A^∨}` comparison
  off the representability path.
- **No Picard mega-project**: no `Pic⁰`, Poincaré bundle, higher direct images
  or coherent cohomology was introduced.  Report:
  `VECTOR_EXTENSION_REPRESENTABILITY_REPORT.md`.

# M-CRYS 6A — universal vector extension of an abelian scheme

- **Classical theorem frozen.**  `ABELIAN_UNIVERSAL_VECTOR_EXTENSION_REPORT.md`
  §1: kernel `ω_{A^∨} = Lie(A^∨)^∨ = (R¹f_*O_A)^∨` (dual derived, not guessed),
  universal property, arbitrary base, base change, and `Lie(E(A)) ≅ H¹_dR(A^∨/S)`.
- **New module** `RequestProject/Crystalline/AbelianUniversalVectorExtension.lean`:
  `Va3.Lie.omegaTangent` (`ω_G = Lie(G)^∨`); the isolated dual-abelian-scheme
  boundary `DualAbelianSchemeDatum` / `DualAbelianSchemeExists`; the canonical
  kernel `canonicalVectorKernelModule` / `HasCanonicalVectorKernel`; the single
  sharp existence boundary `AbelianSchemeUniversalVectorExtensionExists`; the
  actual extension `universalVectorExtension` with proved universality, canonical
  kernel, locally free kernel and fppf projection; the carrier
  `dMessingAbelianUVE = Lie(E(A))^∨` with proved independence of presentation;
  the isolated `UniversalVectorExtensionBaseChangeStatement` and the derived
  `dMessingAbelianUVE_baseChange` (`D_Messing(A) ⊗ R' ≅ D_Messing(A_{R'})`); and
  the Hodge sequence `0 → ω_A → D_Messing(A) → Lie(A^∨) → 0`, derived from the
  isolated `LieOfExtensionExactStatement` and two proved general dualisation
  lemmas for short exact sequences with projective cokernel.
- **No affineness.**  No `IsAffine` occurs in the round-6A layer;
  `RequestProject/Audit/AbelianUVEGuards.lean` and
  `scripts/check_abelian_uve.sh` fail the build / the check if it returns, if the
  kernel stops being pinned, if duality migrates into the existence statement, if
  base change is folded into existence, or if the quarantined architecture
  reappears in the dependency closure.

# M-CRYS 5C — source-certified Messing carrier

- **UVE audit.**  `MESSING_CARRIER_INTEGRATION_REPORT.md`: Vasiu §5.2.2 (and
  Messing LNM 264, Ch. IV) attach the universal vector extension to the abelian
  scheme / p-divisible group itself, not to the finite levels.  Verdict on the
  finite-level tower: **DERIVABLE-BUT-UNPROVED**; it is quarantined in
  `Va3.Dieudonne.Messing.Quarantine` together with `LieAlgebraDatum` and
  `MessingDieudonneCrystalData`, with nothing deleted.
- **fppf exactness.**  New `RequestProject/Crystalline/MessingVectorExtension.lean`:
  `IsFppfCoverMorphism` (Flat + Surjective + LocallyOfFinitePresentation) and
  `MessingVectorExtension`, the source-facing extension notion, with the
  intrinsic finite locally free vector-group class and no `Vec` parameter.
  Proved: uniqueness of the universal extension, base-change stability of fppf
  covers, and the hostile tests showing a categorical `Epi` cannot supply fppf
  exactness.
- **Affineness is load-bearing.**  `LieGroupScheme.lean` gains the gated
  `omegaOfAffine` / `lieOfAffine` (requiring `[IsAffine G.carrier]`) and the
  proved affineness theorems for vector groups, for finite locally free group
  schemes, and hence for the levels `G[p^n]`; affineness of the total space of
  the universal extension is isolated as
  `UniversalVectorExtensionTotalSpaceAffine`.
- **Actual carrier.**  New `RequestProject/Crystalline/MessingDieudonneCarrier.lean`:
  `dMessing X = Lie(X.E)^∨` with independence of the chosen universal extension,
  contravariant functoriality, the induced map from a pullback datum, and the
  single existence boundary `MessingCarrierExistsStatement`.  No Frobenius,
  filtration or connection is attached; Vasiu's further assertions are typed
  targets on the carrier.
- **Guards.**  `RequestProject/Audit/MessingCarrierSourceFidelityGuards.lean`
  (type-level guards, environment checks that the affineness restriction and the
  fppf fields survive, and a transitive dependency-closure check keeping the
  quarantined architecture and the Hom–Witt candidate off the source path) and
  `scripts/check_messing_carrier_fidelity.sh`.

# M-CRYS 4A — Dieudonné source-fidelity / semantic validation

- **Audit and verdict.**  New report `DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`, with
  verdict **C**: the `Hom(G_n, W_n)` construction is not the classical
  contravariant Dieudonné module used by Messing/Vasiu (it vanishes on
  multiplicative type, e.g. `Hom(μ_{p^n}, W_n) = 0`), and Vasiu §5.2.2's object
  is the dual Lie algebra of the universal vector extension, evaluated over the
  divided-power ring `R_e`, with no Verschiebung and with `F¹(M)` the inverse
  image of the Hodge filtration of `H¹_dR(A/V)`.
- **Quarantine, no deletion.**  The verified `F`-`V` module mathematics is kept
  and renamed as a candidate (`HomWittCoefficients`, `homWittCandidateModule`,
  `perfectFieldHomWittCandidateModule`, `HomWittCandidateCrystalExtensionStatement`,
  `FVModule.verImageFiltered`, …), with docstrings stating the scope.
- **New source-facing carrier** `RequestProject/Crystalline/MessingDieudonneCrystal.lean`:
  `MessingDieudonneCrystalData`, following Vasiu's definition in order
  (universal vector extension → Lie → dual → crystal), with existence as one
  boundary and the candidate/source comparison as an unproved, unused statement.
- **Convention corrections.**  `VectorExtension` now carries genuine exactness
  (`proj` epi, `incl` a kernel) and documents Messing's orientation
  (extension *of* `G` by a vector group; `Lie` then dual).
- **Hostile anti-vacuity results** (proved) in
  `RequestProject/Audit/DieudonneSourceFidelityGuards.lean`: degenerate
  coefficient data give the zero module for every `p`-divisible group; the
  coefficient axioms are invariant under swapping `F` and `V`; a Messing datum
  realized by the degenerate candidate would have vanishing dual Lie algebras.
- **Guards**: the new Lean guard module and
  `scripts/check_dieudonne_source_fidelity.sh` (all checks pass).

> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# M-CRYS 4 — Dieudonné crystal + de Rham realization (this iteration)

- **New target category** `Va3.Dieudonne.FVModule`: a Λ-module with a σ-semilinear `F`,
  a σ⁻¹-semilinear `V` and `F V = V F = p`, with morphisms and the **dual** object
  (`FVModule.dual`, `F` and `V` exchanged, all axioms proved).
- **New general mechanism** `Va3.Dieudonne.ModuleObj` / `HomModule`
  (`RequestProject/Crystalline/GroupObjectModule.lean`): if a commutative group object of a
  cartesian monoidal category carries a ring action by group-object endomorphisms, each
  `Hom`-group becomes an actual module; pre-composition is linear and post-composition along
  a σ-equivariant morphism is σ-semilinear.
- **The construction** `Va3.Dieudonne.dieudonneModule`
  (`RequestProject/Crystalline/DieudonneOfPDivisibleGroup.lean`):
  `D(G) = lim_n Hom(G_n, W_n)` from an **actual** `VasiuICM.PDivisibleGroup`, realized as an
  actual `Submodule` of the product of the levels, with `F`, `V` defined by post-composition
  and `F V = V F = p` and both semilinearities **proved**.  Contravariant functoriality
  (`PDivisibleGroup.Hom`, `dieudonneMap`) is proved as well.
- **One structured input**, `Va3.Dieudonne.DieudonneCoefficients` (the Witt group schemes
  `W_n` with their module-scheme structure, `F`, `V`, truncation and all classical relations).
  It is a structure, not an axiom, and `DieudonneCoefficients.trivial` witnesses consistency.
- **Hodge filtration** (`RequestProject/Crystalline/HodgeFiltration.lean`): `V·M` is an actual
  `Submodule`, `p·M ⊆ V·M`, and the quotient is killed by `p`; over `W(k)` the quotient is
  produced as an actual `k`-vector space (`hodgeQuotientModuleOverResidueField`).
- **Perfect-field instance** (`RequestProject/Crystalline/DieudonnePerfectField.lean`) at
  `S = Spec k`, `Λ = W(k)`, `σ` = Witt Frobenius, plus the two classical boundaries
  (finite freeness, full faithfulness) as typed, unproved statements.
- **Boundaries** (`RequestProject/Crystalline/DieudonneCrystalBoundaries.lean`): the crystal
  extension statement (indexed by the actual `p`-divisible group and the actual Witt PD
  thickenings of M-CRYS 3), the universal vector extension (universal property defined,
  **uniqueness proved**, existence a boundary) and the de Rham comparison as a typed
  isomorphism statement, never an opaque predicate.
- **Tensor layer** (`RequestProject/Crystalline/FModuleTensor.lean`): `F`-modules, their
  tensor products with diagonal Frobenius (semilinearity proved) and tensor powers.
- Guards in `RequestProject/Audit/DieudonneCrystalGuards.lean`; axiom audit in
  `RequestProject/Scratch/DieudonneCrystalAxiomAudit.lean`; full report in
  `DIEUDONNE_CRYSTAL_IMPLEMENTATION_REPORT.md`, which also names the exact next dependency
  for Grothendieck–Messing (the crystal extension of §5).


# Changelog — raw-stage universe generalization + canonical decomposition family

## Prompt 1 (complete): generalize the preferred completed-local chain to an arbitrary stage universe
- Generalized `HenselianFiniteAlgebraDecomposition.Factor` from `Type` to `Type*`
  (free factor universe `uFactor`).
- Threaded an independent stage universe `uStage` and factor universe `uFactor`
  through `ActualEtaleAwayPropagation`, `SourceDerivedCompletedLocalTheorem`,
  `CompletedBranchComparison`, and `WittLiftToCover` (`WittLiftToCoverData`).
  The order is `RawCompletedTwoGroupStageSystem.{uR, uV, uGroup, uStage, uFactor}`.
- No preferred-path declaration is fixed to stage universe `0` any longer; the
  standard packages now read `LocalizationTameInvariantPackage.{uStage,uStage,uGroup}`,
  `TameFiniteEtaleInvariantPackage.{u,uStage,uGroup}`,
  `StrictHenselianEtaleLocalTrivialityPackage.{u,uFactor}`.
- Added `RAW_STAGE_UNIVERSE_AUDIT.md` and
  `RequestProject/Scratch/RawStageUniverseRegression.lean` (compile checks at
  pairwise-distinct universes).

## Prompt 2 (§1–§7 complete): canonical decomposition family
- `SingletonHenselianDecomposition.lean`: `singletonPiAlgEquiv`,
  `singletonHenselianDecomposition`, `singletonHenselianFactorFunctoriality`,
  `singletonNormalLocalFactorPackage`, `algEquiv_eq_refl_of_equiv_base`.
- `CanonicalStageZeroInstances.lean`: `TwoGroupTower.stageZero_isNoetherian`,
  `TwoGroupTower.stageZero_to_top_moduleFinite`.
- `CanonicalStageDecomposition.lean`: `CanonicalPositiveStageDecompositionData`,
  the combined `canonicalStageDecomposition`/`canonicalStageFunctoriality`/
  `canonicalStageNormalFactors` (zero singleton + positive data), and
  `canonicalZeroSelectedFactorEquiv`.
- All new declarations are `sorry`-free and verify with only
  `propext`, `Classical.choice`, `Quot.sound`.
- The §8 constructor `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower` and
  §9 formula theorems are documented in
  `CANONICAL_RAW_COMPLETED_SYSTEM_ASSEMBLY_REPORT.md` as the remaining assembly.

# Changelog — continuation: exact factor-stabilizer dichotomy

- Extended `Conditional/HenselianFactorTransitivity.lean` with the exact
  orbit–stabilizer identity for the transitive order-two action on completed
  henselian factors.
- Proved both cardinality branches and their subgroup forms: two factors give
  trivial stabilizer, while one factor gives the full stabilizer.
- These results sharpen the existing one-or-two factor count into the precise
  split/full group-theoretic dichotomy required by the source's §§10–12.

# Iteration 16 (henselian-interface corrections, factor selection, completed base change)

This iteration addresses the three review "control" issues and adds verified
factor-selection and completed-base-change infrastructure.  Lean v4.28.0 /
Mathlib v4.28.0; full project builds (8077 jobs); no `sorry`/`admit`/custom
axioms/`@[implemented_by]`/unsafe declarations.  Every new principal theorem
depends only on `[propext, Classical.choice, Quot.sound]` (the idempotent and
`_tmul` `@[simp]` facts need only `[propext, Quot.sound]`).

## Interface corrections (new-prompt §2, issues 1–2)
- `Conditional/StandardHenselianLocalAlgebra.lean`:
  `HenselianFiniteAlgebraDecomposition` now **requires** `[HenselianLocalRing R]`
  in its type (issue 1), and its index set carries a usable `Fintype` instance
  (`indexFintype`) plus `DecidableEq` (`indexDecEq`) rather than a bare
  `Finite Index` field.
- New `Conditional/CompletedLocalBase.lean`: `GSTCompletedLocalBaseData`
  (new-prompt §5, issue 2) — the source-specific completed strictly henselian
  local base `R = W(k)[[x_1,…,x_d]]` over the selected localization
  `R₀ = (A_i)_{𝔮_i}`: faithfully-flat base map, henselian + separably-closed
  residue field, domain/Noetherian/UFD source properties, Witt-valued evaluation
  with compatibility.  No étaleness or factor conclusion.

## Verified factor selection (new-prompt §3, issue 3)
New `Conditional/HenselianFactorSelection.lean`:
- `IsLocalRing.isIdempotentElem_eq_zero_or_one` — idempotents in a commutative
  local ring are trivial.
- `existsUnique_proj_of_map_to_local` — a unital ring hom from a finite product
  of commutative rings to a local ring factors through **exactly one**
  projection.  (Not in Mathlib in this shape.)
- Structure-level `HenselianFiniteAlgebraDecomposition.factorProjection`,
  `factorIdempotent`, `factorIdempotent_isIdempotent`,
  `factorIdempotent_orthogonal`, `sum_factorIdempotent_eq_one`,
  `factorProjection_factorIdempotent_self`, and
  `existsUnique_factor_of_map_to_local` (transport of the general fact along the
  product decomposition — the fact that lets a section select a unique local
  factor).

## Functoriality package (new-prompt §4, permitted by §28)
- `HenselianFactorFunctoriality` (in `HenselianFactorSelection.lean`): standard
  functoriality of the factor decomposition under `R`-algebra automorphisms —
  a monoid hom `(C ≃ₐ[R] C) →* Equiv.Perm Index`, factorwise algebra
  isomorphisms, and projection compatibility; asserts no transitivity /
  stabilizer order / dichotomy / étaleness.  Derived `factorIndexAction` gives
  `MulAction Q Index` for any `Q →* (C ≃ₐ[R] C)`.  (Packaged rather than derived
  from an arbitrary chosen product decomposition, which is artificial.)

## Completed base change (new-prompt §7)
New `Conditional/CompletedBaseChange.lean` (abstract in the base map `R₀ → R`):
`CompletedBaseChange` (`Ĉ = R ⊗_{R₀} C`), `completedBaseChange_moduleFinite`
(`Module.Finite R Ĉ`), and `completedBaseChangeSection` from compatible maps
`R → V`, `C → V`, with pure-tensor `@[simp]` computation rules.

## Status of the boxed target
`sectioned_finite_twoGroup_localCover_isEtale` remains **open**.  The downstream
deductions (§8–§27: completed quotient action and invariants, factor
transitivity vs. `decompositionSubgroup`, split/full order-two dichotomy,
first-bad-stage, horizontal parity, local 2-group étaleness, Witt-lift branch
étaleness, finite-level GST) require the completed strictly henselian base to be
*constructed* for the actual stage tower (instantiating
`GSTCompletedLocalBaseData` from the geometric completion) — the source's
geometric input — and are, per §28, not permitted to be packaged.  They are not
fabricated as structure fields.

---

# Changelog — iteration 15 (finite henselian base-change correction)

This iteration applies the **architectural correction** flagged in the review:
the finite adjacent object over the base local ring `R_i = (A_i)_{q_i}` is **not**
the upper-prime localization `(A_{i+1})_{q_{i+1}}` (which need not be finite over
`R_i`), but the base-changed algebra `C_{i+1} = R_i (x)_{A_i} A_{i+1}
= (q_i.primeCompl)^{-1} A_{i+1}`.  All new declarations are verified (Lean
v4.28.0 / Mathlib v4.28.0), no `sorry`/`admit`/custom axioms/unsafe declarations;
every new principal theorem depends only on `[propext, Classical.choice,
Quot.sound]`.  Full project builds (8074 jobs).

New file `RequestProject/Verified/LocalizationInvariant.lean` (new-prompt 11):
- `locAut`, `locAutHom`, `locMulSemiringAction` -- the induced `Q`-action on a
  localization `SB` of `B` at the image of a base submonoid `M` of `A`.
- `loc_smul_algebraMap` -- the lifted action extends the action on `B`.
- `isInvariant_localization` -- the localized fixed-ring theorem `(M^-1 B)^Q =
  M^-1 A` for a finite group acting on a domain `B` with `A = B^Q` and `M`
  mapping to non-zero-divisors.  Localized analogue of `isInvariant_fractionRing`.

New file `RequestProject/Verified/AdjacentLocalizationInvariant.lean`
(new-prompt 6, 11):
- `primeCompl_image_le_nonZeroDivisors`; `adjacent_selectedLocal_isInvariant`
  (`C_{i+1}^{Q_i} = R_i`); `AdjacentBaseChange` = `C_{i+1}`;
  `adjacentBaseChange_moduleFinite` (`Module.Finite R_i C_{i+1}`);
  `adjacentBaseChangeSection` (section extends to `C_{i+1} -> V`).

New file `RequestProject/Verified/SwapInvariants.lean` (new-prompt 9, Case A):
- `diagonalRingHom`, `swapFixedSubring`, `swap_fixed_iff`,
  `range_diagonalRingHom_eq_swapFixed`, `diagonalRingEquiv_swapFixed`
  (`F ~=+* (F x F)^swap`) -- the diagonal-invariants argument for the split
  order-two factor.

New file `RequestProject/Conditional/StandardHenselianLocalAlgebra.lean`
(new-prompt 5, 10, 12, 20): honest external interfaces carrying only standard
local-algebra content (with references) -- `HenselianFiniteAlgebraDecomposition`,
`StrictHenselianEtaleLocalTrivialityPackage`, `HeightOneLocalizationDVRPackage`.
None assert any Vasiu-specific deduction.

New audit `GST_LOCAL_BASE_AUDIT.md` (new-prompt 3): pins the local base to
`R = W(k)[[x_1,...,x_d]]`, `k` algebraically closed (complete / strictly
henselian, after completion), answering the six audit questions with source
references.

# Changelog — iteration 14 (fixed-field / localization bridge)

This iteration builds the **fixed-field / localization bridge** that converts the
adjacent order-two quotient action into the actual quadratic stages, selected
primes and selected local tower.  All new declarations are verified (Lean
v4.28.0 / Mathlib v4.28.0), with no `sorry`/`admit`/custom axioms/unsafe
declarations; every new principal declaration depends only on
`[propext, Classical.choice, Quot.sound]`.  Full project builds (8070 jobs).

New file `RequestProject/Verified/AdjacentQuotientAlgAction.lean` (new-prompt §2):
- `adjacentQuotientAction_fixes_base`, `adjacentQuotient_smulCommClass`.
- `adjacentQuotientAlgAction : Q_i →* (A_{i+1} ≃ₐ[A_i] A_{i+1})` — the quotient
  action as `A_i`-algebra automorphisms; `adjacentQuotientAlgAction_toRingEquiv`,
  `adjacentQuotientAlgAction_mk` (compatibility with representatives).

New file `RequestProject/Verified/StageModuleFinite.lean` (new-prompt §3):
- `zero_le_stage`, `stageOfZero`, `stage_moduleFinite_over_zero`
  (`Module.Finite A₀ A_i` from Noetherian `A₀` and module-finite `B`),
  `adjacent_moduleFinite` (`Module.Finite A_i A_{i+1}`).

New file `RequestProject/Verified/StageFractionField.lean` (new-prompt §4–§6):
- Generic layer: `fracAction`, `fracAction_algebraMap`, `fracMulSemiringAction`,
  `prod_smul_invariant`, `exists_num_mul_prod_denom`, `frac_smul_algebraMap`,
  `invariant_num_of_invariant`, `isInvariant_fractionRing` (the fixed-field
  theorem `Frac(B)^Q = Frac(A)` via the orbit-norm/denominator argument),
  `isIntegrallyClosed_of_isInvariant` (normality of an invariant ring).
- Tower layer: `adjacent_faithfulSMul`, `adjacentFractionAction` (§5),
  `adjacentFractionAction_algebraMap`, `adjacent_fraction_isInvariant`
  (`Frac(A_{i+1})^{Q_i} = Frac(A_i)`, §6), `stage_isIntegrallyClosed` (§4).

New file `RequestProject/Verified/AdjacentGenericFibre.lean` (new-prompt §7):
- group helpers `card_two_sq_eq_one`, `card_two_exists_ne_one`,
  `card_two_eq_one_or`;
- `adjacent_generic_trivial_or_quadratic` — the trivial/quadratic dichotomy,
  producing genuine `QuadraticGenericFiberData` (via
  `QuadraticGenericFiberData.ofOrderTwoAut`) in the nontrivial case.

New file `RequestProject/Verified/StagePrimes.lean` (new-prompt §8):
- `stagePrime` (`𝔮_i = s_i⁻¹(𝔪_V)`), `stagePrime_isPrime`,
  `stagePrime_comap_adjacent` (`𝔮_{i+1} ∩ A_i = 𝔮_i`), `stagePrime_last`.

New file `RequestProject/Verified/StageLocalization.lean` (new-prompt §9):
- `SelectedLocal` (`R_i = (A_i)_{𝔮_i}`), `localizedAdjacentHom` (`R_i → R_{i+1}`),
  `localizedStageSection` (`R_i → V`, denominators become units), and
  `localizedStageSection_comp` (compatibility at adjacent stages).

New file `RequestProject/Verified/DecompositionSubgroup.lean` (new-prompt §10, partial):
- `decompositionSubgroup` (`D_i = Stab_{Q_i}(𝔮_{i+1})`),
  `decompositionSubgroup_card` (`|D_i| ∈ {1,2}`).

All files imported by `RequestProject/Main.lean`.

# Changelog — iteration 13 (Phase I adjacent quotient action; Phase II integrality)

This iteration proves the **minimum acceptance target** of the current long-run
instructions and one Phase II downstream consumer. All verified (Lean v4.28.0 /
Mathlib v4.28.0), no `sorry`/`admit`/custom axioms/unsafe declarations; every new
principal declaration depends only on `[propext, Classical.choice, Quot.sound]`.

New file `RequestProject/Verified/AdjacentQuotientAction.lean` (protocol Phase I
§5–§8; addendum §5):
- `TwoGroupTower.AdjacentQuotient T i hi` — the quotient group
  `Q_i = H_i / (H_{i+1}).subgroupOf (H_i)` (§5).
- `TwoGroupTower.smul_mem_stage` — `g ∈ H_i`, `x ∈ B^{H_{i+1}}` ⟹ `g•x ∈ B^{H_{i+1}}`,
  via normality `H_{i+1} ◁ H_i` (§6 / addendum §5.1).
- `TwoGroupTower.restrictedStageAction` — `MulSemiringAction (H_i) (A_{i+1})` (§6).
- `TwoGroupTower.restrictedStageHom` — the same as `H_i →* RingAut (A_{i+1})`.
- `TwoGroupTower.subgroupOf_le_ker` — `H_{i+1}` acts trivially on `A_{i+1}` (addendum §5.2).
- `TwoGroupTower.adjacentQuotientAction` — descended action `Q_i →* RingAut (A_{i+1})`
  via `QuotientGroup.lift` (§7 / addendum §5.3). **[MINIMUM TARGET]**
- `TwoGroupTower.adjacentQuotientAction_mk` — compatibility with the `H_i`-action (§7).
- `TwoGroupTower.adjacent_isInvariant` — fixed-ring identity `(A_{i+1})^{Q_i} = A_i`
  as `Algebra.IsInvariant A_i A_{i+1} Q_i` (§8 / addendum §5.4). **[MINIMUM TARGET]**

New file `RequestProject/Verified/AdjacentStageProperties.lean` (Phase II §11–§12):
- `TwoGroupTower.stage_isDomain` — each stage ring is a domain when `B` is (§12).
- `TwoGroupTower.adjacent_isIntegral` — `A_i → A_{i+1}` is integral, from
  `adjacent_isInvariant` + `Algebra.IsInvariant.isIntegral` (§11).

Both files imported by `RequestProject/Main.lean`; full `lake build` clean.

### Corrected milestone status (addendum §2)
The previous summary's claim that the stage-ring chain "delivers the stated
Minimum outcome in full" referred to an older instruction set. Under the current
instructions the minimum outcome is `adjacentQuotientAction` + `adjacent_isInvariant`,
which this iteration proves. The stage-ring chain is a *completed prerequisite*,
not completion of the current minimum target.

### Corrected progress estimates (addendum §4; not line/theorem-count based)
- **A. Local GST algebraic kernel** (Kummer/DVR, quadratic normalization, Galois
  prime propagation, finite 2-group tower, selected local branch, Witt-lift local
  étaleness): ~55–65%. Now includes the adjacent quotient action, fixed-ring
  identity, and adjacent integrality; open: selected localizations, decomposition
  subgroup, first-bad-stage quadratic contradiction (`sectioned_finite_twoGroup_localCover_isEtale`).
- **B. Full GST going-up kernel** (also Witt-lift-to-cover, ordinary/canonical
  density, purity, finite-level global argument, inverse limit): ~40–50%.
- **C. Full minimal Vasiu integral-model kernel** (also Hodge-type tensor
  stabilizer, crystalline integrality, PD bridge, deformation/tangent, completed
  local ring, quotient/Hodge-cover descent, final assembly): ~25–30%.

### Thesis source policy
Created `THESIS_SOURCE_REQUEST.md` (narrow, non-OCR). The scanned thesis is
treated as unavailable; no OCR/transcription/PDF dependency was used.

# Changelog — iteration 12 (Phase I algebra layer; Phase III quadratic generic-fibre core)

This iteration adds the actual chain of stage ring extensions and the Phase III
square-root generator, all verified (Lean v4.28.0 / Mathlib v4.28.0), with only
`[propext, Classical.choice, Quot.sound]`.

New verified declarations:
- `Verified/TwoGroupTowerAlgebra.lean` (protocol §3–§5): `StageRing`,
  `stageIncl`, `adjacentHom` (`A_i → A_{i+1}` from the derived `invRing_mono`),
  `stageIncl_comp_adjacentHom` (inclusion compatibility), `lastEquiv` (`A_n ≃ B`),
  `zeroEquiv` (`A_0 ≃ B^G`), `stageSection` (restriction of a global section to
  each stage) and `stageSection_comp_adjacentHom` (`s_{i+1}|_{A_i} = s_i`),
  `stageSection_last`.
- `Verified/QuadraticFromOrderTwo.lean` (protocol §13–§14):
  `exists_sqrtGenerator_of_orderTwo_aut` (order-two automorphism with fixed field
  `K` and `2 ≠ 0` ⟹ `L = K(t)`, `σ t = -t`, `t² ∈ K`);
  `algebraMap_surjective_of_orderTwo_trivial` (trivial-stage case);
  `orderTwo_trivial_or_sqrtGenerator` (trivial/quadratic dichotomy);
  `QuadraticGenericFiberData.ofOrderTwoAut` (bridge producing the verified
  `QuadraticGenericFiberData` consumed by `sectioned_quadratic_normalization_isEtale`).

Doc corrections: stale `Open/GSTGaloisTower.lean` reference in
`Conditional/GSTFiniteLevel.lean` replaced by the verified Galois-propagation
modules; `MATHLIB_GAPS.md` status corrected (quadratic étale theorem is proved).
All new modules imported by `RequestProject/Main.lean`.

---

# Changelog — iteration 11 (Phase I complete: sectioned quadratic → finite étale; Phase II tower backbone)

This iteration proves, in full, the sectioned-quadratic-normalization **finite
étaleness** theorem (the Phase-I minimum target) and the verified finite
`2`-group invariant-ring tower backbone (Phase II §7–8, §10).  Everything builds
cleanly under Lean `v4.28.0` / Mathlib `v4.28.0`; every new principal theorem
depends only on `[propext, Classical.choice, Quot.sound]`.  No `sorry`, `admit`,
custom axioms, or unsafe declarations.

## Phase I — `sectioned_quadratic_normalization_isEtale` (deliverable 11) — PROVED
`RequestProject/Verified/SectionedQuadraticEtale.lean` (new file):
- `sectioned_quadratic_normalization_isEtale (D) (hTwo : IsUnit (2:R)) : Algebra.Etale R E`
  — the Phase-I main theorem: from actual sectioned quadratic normalization data
  and `2 ∈ Rˣ`, the cover `R → E` is étale.  Proof by the unit square class
  `z ∼ u`: either the trivial component `R ≃ E`, or `R[T]/(T²-u) ≃ E` with
  `R[T]/(T²-u)` finite étale (`kummerAlgebra_isEtale_of_exponent_zero`).
  Étaleness transports along the `R`-algebra equivalence.
- Supporting verified lemmas (all `[propext, Classical.choice, Quot.sound]`):
  `adjustedRoot_generates`, `exists_unit_squareRoot`, `caseA_algebraMap_surjective`
  (trivial component), `generator_not_in_base`, `one_e_linearIndependent`,
  `adjoinRoot_liftHom_injective`, `adjoinRoot_liftHom_range`,
  `exists_fractionRing_coords`, `mem_base_of_natDegree_minpoly_le_one`,
  `minpoly_frac_eq_quad` (the trace/norm minimal polynomial), `coords_mem_range`
  (integral-closure descent using `minpoly.isIntegrallyClosed_eq_field_fractions`),
  and `adjoin_singleton_eq_top_of_normal` (`R[e] = E`).
- Wiring: the file is imported by `RequestProject/Main.lean`.  The former
  `Open.sectioned_quadratic_normalization_isEtale_conjecture` was **deleted** from
  `Open/SectionedQuadraticTargets.lean` (replaced by a note pointing to the proved
  theorem).

## Phase II — verified finite `2`-group invariant-ring tower (§7–8, §10)
`RequestProject/Verified/TwoGroupTower.lean` (new file):
- `invariantSubring_mono_of_subgroup_le` (§7) — `H₂ ≤ H₁ ⟹ B^{H₁} ⊆ B^{H₂}`.
- `fixedPoints_bot_eq_top` (§8) — `B^{1} = B`.
- `fixedPoints_top_eq_group` (§8) — `B^{⊤} = B^{G}`.
- `TwoGroupTower` — tower data derived from one finite `2`-group action, with
  `invRing_mono`, `invRing_last` (`Aₙ = B`), `invRing_zero` (`A₀ = B^G`) as
  **derived theorems** (not stored fields), `adjacentQuotient_card_eq_two`
  (`|Q_i| = 2`, §10), `adjacentQuotient_normal`, and `exists_of_card`.
- The earlier `Open.TwoGroupInvariantTowerData` (which *stored* `invRing_mono`)
  was removed and superseded by this verified tower.

## Honest status of later phases
Phases II §9/§11 (section restriction as a V-algebra map, module-finiteness of
intermediate invariant rings), III (sectioned finite `2`-group cover étale via
the first-bad-stage argument), IV (Witt lifts to the cover), and V (conditional
finite-level GST) remain **open**.  `OneKummerLiftPerVerticalComponent` and the
purity/density conditional inputs are unchanged.  Nothing in these later phases is
claimed proved.
# Changelog — iteration 10 (source-faithful sectioned quadratic stage)

This iteration replaces the earlier propositional interface for the sectioned
quadratic stage with an **actual generic-quadratic + normalization** proof, and
corrects the invariant-ring data.  Everything builds cleanly under Lean
`v4.28.0` / Mathlib `v4.28.0`; every new principal theorem depends only on
`[propext, Classical.choice, Quot.sound]`.  No `sorry`, `admit`, custom axioms,
or unsafe declarations.

## Invariant-ring data correction (protocol §3, deliverable 1)
- `RequestProject/Verified/GaloisPropagation.lean`:
  - `FiniteGroupQuotientData` now carries the field
    `algebraMap_injective : Function.Injective (algebraMap A B)` (the inclusion
    hypothesis making `A ≃ B^G` correct).
  - `FiniteGroupQuotientData.fixedRingEquiv : A ≃+* FixedPoints.subring B G` no
    longer requires a separate `[FaithfulSMul A B]` typeclass at the use site;
    injectivity comes from the structure itself.
  - `FiniteGaloisAlgebraData` inherits the new field; the verified transitivity
    theorems are unchanged.

## Sectioned quadratic stage — source-faithful proof (protocol §4–11, deliverables 2–10)
- `RequestProject/Verified/SectionedQuadraticNormalization.lean` (new content):
  - `fractionRing_squareRepresentative` — **PROVED** (deliverable 4): every
    nonzero `z ∈ Frac(R)` is `algebraMap R _ z₀ · s²` with `z₀ ∈ R`, `s ∈ Frac(R)`
    nonzero (denominator clearing `z = a/b = ab·(1/b)²`).
  - `HorizontalEvenMultiplicity` — the even-horizontal-valuation condition on the
    integral representative.
  - induced fraction-field algebra `Algebra (FractionRing R) (FractionRing E)`
    (via `FractionRing.liftAlgebra`) + scalar tower (deliverable 3, §4).
  - `QuadraticGenericFiberData` — **actual** generic quadratic extension
    `Frac(E) = Frac(R)(√z)` (`z`, `root`, `root_sq`, `generates`), with
    `integralRepresentative`/`integralRepresentative_spec` (deliverable 3).
  - `fractionField_quadratic_squareclass_normalForm` — **PROVED** (deliverable 5):
    `z ∼ u` or `z ∼ π·u` in `Frac(R)^×/Frac(R)^{×2}`.
  - `exists_adjustedRoot` — **PROVED** (deliverable 6): the adjusted root
    `t = root/s` with `t² = algebraMap E _ (algebraMap R E c)`.
  - `adjustedRoot_mem_normalization` — **PROVED** (deliverable 7): normality pulls
    `t` into `E`.
  - `ActualSectionedQuadraticNormalizationData` — the accurate data structure
    (deliverable 10); `verticalSquareclassCase`.
  - `section_rules_out_vertical_squareclass` — **PROVED** (deliverable 9): the
    section `E → V` alone excludes the ramified class `π·u` (no `b ∈ V` supplied).
  - `sectioned_quadratic_squareclass_is_unramified` — **PROVED** (deliverable 10,
    main acceptance target): sectioned quadratic normalization ⟹ `z ∼ u`.
  - the earlier `SectionedQuadraticNormalizationData` / `...Etale` were **removed**
    from the verified file and demoted to `Open` (see below).

## Open interfaces (protocol §2, §11–12, §14, deliverables 2, 11, 12)
- `RequestProject/Open/SectionedQuadraticTargets.lean` (new):
  - `SectionedFiniteNormalizationSkeleton` — demoted former structure (finite
    normal + section only; not a quadratic normalization).
  - `sectioned_quadratic_normalization_isEtale_conjecture` — the preferred étale
    target, stated as an unproved `Prop` conjecture (integral-closure uniqueness
    identification `E ≃ R[T]/(T²-u)` not formalized).
  - `TwoGroupInvariantTowerData` — precise open interface for the future
    invariant-ring tower; its group-series backbone is the verified
    `finite_twoGroup_has_indexTwo_subnormalSeries`
    (`twoGroupInvariantTowerData_series_exists`).

---

# Changelog — iteration 9 (invariant-ring transitivity + Stage A square-class + finite 2-group series)

This iteration converts the previously-*assumed* prime-fibre transitivity into a
**theorem**, proves the flagged **Stage A square-class normal form**, proves the
**finite 2-group index-two subnormal series**, corrects terminology/scope, and
reorganizes the conditional inputs.

## Alternate acceptance target — PROVED (prime transitivity from the invariant ring)
- `RequestProject/Verified/GaloisPropagation.lean`:
  - `FiniteGroupQuotientData A B G` — finite `G`-action (`MulSemiringAction`,
    `SMulCommClass G A B`, `Finite G`) with `A` the ring of invariants
    (`Algebra.IsInvariant A B G`) and `Module.Finite A B`.
  - `FiniteGroupQuotientData.fixedRingEquiv : A ≃+* FixedPoints.subring B G`
    (under `FaithfulSMul A B`), the genuine invariant-ring equivalence preserving
    the algebra map.
  - `primes_transitive_of_fixedRing` — **PROVED**: two primes of `B` over the same
    prime of `A` are `G`-conjugate (`primeTransform (galoisActionHom A B g)`), via
    Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq` and the convention
    bridge `primeTransform_toAlgEquiv_eq_pointwise_smul`.
  - `FiniteGaloisAlgebraData` now **extends `FiniteGroupQuotientData`** and has **no
    `primes_transitive` field**; transitivity is the derived lemma
    `FiniteGaloisAlgebraData.primes_transitive`.

## Preferred acceptance target — Stage A PROVED, Stage B PROVED, structure + interface
- `RequestProject/Verified/SectionedQuadraticNormalization.lean`:
  - `even_counts_prod_isSquare`, `prod_eq_pow_mul_unit_of_forall_assoc`,
    `squareclass_rest_even_counts` — helpers (all proved).
  - `quadratic_squareclass_normalForm` — **PROVED** (deliverable 8): over a UFD, if
    every prime not associate to `π` has even multiplicity in `z ≠ 0`, then
    `z = u·s²` or `z = π·u·s²`. Derived (not assumed) via `normalizedFactors` and
    `emultiplicity_eq_count_normalizedFactors`.
  - `sectioned_second_case_contradiction` — **PROVED** (Stage B): a DVR element has
    no `b² = π·u`, from the verified `no_sqrt_unit_mul_uniformizer`.
  - `SectionedQuadraticNormalizationData` (deliverable 7) and
    `SectionedQuadraticNormalizationEtale` (deliverable 9, honest `Prop`
    interface: the full deduction + Stage C power-series instantiation remain).

## Finite 2-group subnormal series — PROVED (deliverable 10)
- `RequestProject/Verified/FiniteTwoGroupSeries.lean`:
  `finite_twoGroup_has_indexTwo_subnormalSeries` — for `Nat.card G = 2^n`, a chain
  `H : ℕ → Subgroup G`, `H 0 = ⊤`, `H n = ⊥`, each step index 2 and normal. Via
  `Sylow.exists_subgroup_card_pow_succ` and `Subgroup.normal_of_index_eq_two`.

## Renaming / terminology / reorganization
- `finiteEtale_of_purity_and_componentwise_kummer_lifts` →
  `etale_of_purity_and_all_vertical_branches_etale` (concludes `Algebra.Etale`
  only; docstrings corrected; deliverables 1–2).
- `gst_finiteLevel_conditional` docstring corrected: concludes `Algebra.Etale`,
  not "finite étale".
- Removed stale `Open/GSTGaloisTower.lean` (deliverable 3).
- `Open/GSTOrdinaryDensity.lean` rewritten (deliverable 4): `WittLiftPointData`,
  `wittReductionSet`, `GSTCanonicalLiftReductionsDense := Dense (…)` — density only.
- `OneKummerLiftPerVerticalComponent` and
  `allVerticalBranchesEtale_of_galois_and_oneKummerLift` moved to
  `Conditional/ComponentwiseKummerInput.lean` (protocol §2).

All principal new theorems verify with only `[propext, Classical.choice, Quot.sound]`.

---

# Changelog — iteration 8 (finite Galois propagation of étaleness)

This iteration replaces the previously-assumed strong hypothesis
`LiftedEtaleLocusMeetsEveryVerticalComponent` by a **theorem derived from an actual
finite `A`-linear Galois action**, discharging the key `Open` propagation gap.

## New verified mathematics (`RequestProject/Verified/GaloisPropagation.lean`)

* `primeTransform σ q` — the action of an `A`-algebra automorphism `σ : B ≃ₐ[A] B`
  on a prime `q ⊆ B`; `primeTransform_isPrime`, `primeTransform_comap`,
  `primeTransform_one`, `primeTransform_trans` (protocol §5).
* `primeCompl_map`, `locAlgEquiv` — the induced `A`-algebra equivalence of
  localizations `B_{primeTransform σ q} ≃ₐ[A] B_q` (protocol §6).
* `etaleAtPrime_primeTransform` — **proved** Galois invariance: étaleness at `q`
  transports to étaleness at `primeTransform σ q` (protocol §7).  The base
  localizations agree (`primeTransform_comap`), giving an étale `A_𝔭 ≃ A_𝔭'`, and
  `Algebra.Etale.comp` + `etaleAtPrime_of_equiv` transport étaleness.
* `FiniteGaloisAlgebraData A B G` — genuine finite **`A`-linear** Galois-cover
  data (`action : G →* (B ≃ₐ[A] B)`, `Module.Finite A B`, prime transitivity),
  replacing the earlier `MulSemiringAction` that need not fix `A` (protocol §4).
* `etaleAtPrime_of_same_galois_orbit`, `all_branches_etale_of_one` — the
  acceptance target (protocol §8): one étale branch above `𝔭` + `A`-linear Galois
  action + transitivity ⟹ every branch above `𝔭` is étale.  No 2-group needed.

## Wiring (`RequestProject/Verified/GaloisElimination.lean`)

* `IsFiniteEtaleAlgebra A B` — bundles `Module.Finite A B` and `Algebra.Etale A B`
  (protocol §1: `Algebra.Etale` alone is not module-finite).
* `BranchedAtBasePrime`, `baseBranchLocus` — the branch locus on the base
  `Spec A` (protocol §3).
* `OneKummerLiftPerVerticalComponent` — one chosen étale branch per special-fibre
  component, via a local Kummer presentation + generic lift (protocol §9).
* `allVerticalBranchesEtale_of_galois_and_oneKummerLift` — **proved** (protocol
  §10): invokes `etaleAtPrime_of_localKummerPresentation` and
  `all_branches_etale_of_one` to produce
  `LiftedEtaleLocusMeetsEveryVerticalComponent`.

## Conditional assembly (`RequestProject/Conditional/GSTFiniteLevel.lean`)

* `gst_preabelian_finiteLevel_conditional` — **proved** conditional theorem
  concluding `IsFiniteEtaleAlgebra A B` by invoking the full new chain (Galois +
  Kummer wiring, then affine purity elimination, then `D.finite`).  Reachable from
  `Main` (which imports `GSTFiniteLevel`), so the new theorems are logically used,
  not merely imported.

## Deprecations / docs (protocol §12, §16, §17)

* `Open/GSTGaloisTower.lean`: `GaloisPropagatesEtaleness` and
  `SingleLiftGivesComponentwiseControl` marked **superseded** by the verified
  replacements; retained for reference, unused.
* New `GST_8_2_QUADRATIC_STAGE_AUDIT.md`: corrects the over-quick order-2
  inference and separates inertia / deck-group / intermediate-extension /
  strict-henselization layers; the quadratic-stage reduction stays `Open`.

All new theorems verify with only `propext`, `Classical.choice`, `Quot.sound`;
the whole library builds with no `sorry`, `admit`, custom axioms, or unsafe
declarations.

# Changelog — iteration 7 (concrete affine finite-cover: one fixed `A → B`)

This iteration replaces the topological proxy of iteration 6 with **concrete
algebraic geometry over one fixed finite ring extension `A → B`** (base DVR `V`,
uniformizer `π`), per the "Replace the Topological Proxy with an Actual Finite
Cover" instructions.

## Status correction (protocol §1)

* Verified now: *the density-versus-component contradiction has been verified in an
  abstract Noetherian topological space* (`Foundations/NoetherianTopology.lean`).
* **Not** claimed: "the finite-level density–purity theorem has been formalized".
  The finite-level conclusion of `GST` Cor. 8.2.3, scheme-theoretic branch-locus
  construction, verticality at the scheme level, the codim-one consequence of
  purity, identification of vertical codim-one subsets with special-fibre
  components, and globalization of local Kummer presentations remain unproved.

## Renames / removals (protocol §2, §16)

* `Verified/BranchLocus.lean` removed.  `FiniteCoverPurityData` →
  `Foundations.PureBadLocusTopologicalData` (a topological proxy with an arbitrary
  predicate `Good`, no `branch_eq` field, bad locus *defined* by `{y | ¬ Good y}`).
* `etale_everywhere_of_dense_kummer_lifts` →
  `Verified.good_everywhere_of_dense_separate_kummer_lifts` (renamed to reflect it
  concerns *separately supplied* local Kummer algebras, not localizations of one
  cover).
* Abstract topology moved to `Foundations/NoetherianTopology.lean`.

## New concrete algebra (`Verified/`, no `sorry`, only `propext/Classical.choice/Quot.sound`)

* `EtaleAtPrime A B q` — étaleness of the localized map `A_𝔭 → B_𝔮` via
  `Localization.localRingHom` (protocol §4); `nonEtaleLocus A B` defined from it;
  `notMem_nonEtaleLocus_iff` (protocol §5).
* `etaleAtPrime_of_equiv` — transport of étaleness across an `A_𝔭`-algebra
  equivalence (deliverable 5).
* `etale_of_forall_etaleAtPrime` — **local-to-global** étaleness for a finitely
  presented `A → B` (genuine theorem via Mathlib's `etaleLocus_eq_univ_iff`).
* `LocalKummerPresentation A B q` + `etaleAtPrime_of_localKummerPresentation` —
  the **minimum vertical slice**: a local Kummer presentation of the actual
  localization `B_𝔮` + a generic lift ⇒ `A → B` étale at `𝔮` (deliverables 6, 7).
* `GenericallyEtaleAwayUniformizer` + `nonEtalePrime_contains_uniformizer` —
  non-étale primes are vertical under generic étaleness (deliverable 8).
* `heightOnePrimeContainingElement_isMinimalOver` /
  `...Uniformizer...` — a height-one prime containing the uniformizer is minimal
  over `(π)` (deliverable 9), proved for a domain.
* `AffinePurityInput`, `LiftedEtaleLocusMeetsEveryVerticalComponent`,
  `finiteEtale_of_purity_and_componentwise_kummer_lifts` — the affine finite-level
  elimination over one fixed `A → B` (deliverables 10, 11), **invoked** by
  `Conditional.gst_finiteLevel_conditional` (deliverable 14).

## Conditional / Open interfaces

* `Conditional/ZariskiNagataPurity.lean` (purity consequence),
  `Conditional/GSTFiniteLevel.lean` (invokes the affine theorem).
* `Open/GSTOrdinaryDensity.lean` (Prop. 8.2.2 affine interface),
  `Open/GSTGaloisTower.lean` (the missing Galois/pro-2 propagation lemma,
  deliverable 13).

## Documentation

* `GST_8_2_GALOIS_AUDIT.md` (deliverable 12), `SOURCE_LEDGER.md` purity-citation
  correction (deliverable 15), `DEPENDENCY_GRAPH.md` imported/invoked/required
  table (deliverable 14), `AXIOMS.md` (deliverable 15).

---

# Changelog — iteration 6 (GST source; finite-level branch-locus elimination)

This iteration corrects the source ledger, extracts the `GST` monograph, renames
two misclassified theorems, and adds a genuinely new **geometric** theorem: the
finite-level density–branch-locus elimination of `GST` Corollary 8.2.3, with the
density argument fully proved and purity kept as a structured conditional input.

The project remains `sorry`-free with no `admit`, unsafe declarations, custom
axioms, or `@[implemented_by]`.  Builds under Lean `v4.28.0` / Mathlib `v4.28.0`.
All new theorems verify with only `propext`, `Classical.choice`, `Quot.sound`.

## 1. Source correction (not counted as mathematical progress)

* `arXiv-math0208216v4.gz` is identified as the `GST` source (Vasiu,
  *Generalized Serre–Tate Ordinary Theory*, `arXiv:math/0208216v4`) and
  decompressed to `GST_src/ST.tex`.
* Proposition 8.2.2, Corollary 8.2.3, §8.2.4, Lemma 8.2.1, Theorem 1.6.1 and
  Theorem 1.6.3(a) transcribed with `ST.tex` line numbers into `SOURCE_LEDGER.md`.
* Every `GST — not supplied` / `[monograph — not supplied]` flag corrected in
  `SOURCE_LEDGER.md`, `LEDGER.md`, `MOONEN_AUDIT.md`.
* Purity source pinned: `[Gr2, Exp. X, Thm. 3.4(i)]` = SGA 2 Zariski–Nagata
  purity of the branch locus (`SOURCE_LEDGER.md` §2).
* Terminology note on Vasiu's "pro-étale" (inverse system of finite étale covers)
  added (`SOURCE_LEDGER.md` §3).

## 2. Theorem renaming (not counted as mathematical progress)

* `dvr_restricted_purity` → `dvr_etale_of_finite_torsionFree_formallyUnramified`
  (it is a one-dimensional étaleness criterion, **not** Zariski–Nagata purity;
  docstring corrected).
* `tame_going_up_from_global_purity_inputs` →
  `tame_going_up_of_density_purity_and_descent`, with a docstring enumerating all
  unformalized inputs (density, purity, pro-étaleness, smoothness/EP descent).

## 3. New geometric theorem (`RequestProject/Verified/BranchLocus.lean`)

* `dense_meets_irreducibleComponent` — a dense subset of a Noetherian space meets
  every irreducible component (the Section-10 density subtlety, proved).
* `FiniteCoverPurityData` — structured purity datum (branch locus = non-étale
  locus, closed; purity gives a full irreducible component).
* `branchLocus_eq_empty_of_dense_etaleLocus`, `etaleAt_of_dense_etaleLocus` — the
  branch-locus elimination theorem: dense étale locus + structured purity ⇒
  branch locus empty ⇒ finite étale everywhere.  Density fully proved.
* `verticalCodimOne_isXkComponent` — the vertical codimension-one lemma via
  `Order.coheight` (codim-1 irreducible in the fibre inside a codim-1 component
  equals that component).
* `etale_everywhere_of_dense_kummer_lifts` — capstone: density + structured
  purity + the verified `local_kummer_going_up` ⇒ the finite Kummer cover is
  étale everywhere.  Visibly invokes the existing Kummer module.

## 4. Documentation work (not counted as mathematical progress)

* `GST_8_2_AUDIT.md` — new sentence-by-sentence dependency audit of
  §§8.2.2–8.2.4, with the eight explicit uses classified.
* `Open.ordinaryLifts_dense_8_2_2` — precise open statement of Prop. 8.2.2 with
  concrete objects.
* `DEPENDENCY_GRAPH.md`, `MATHLIB_GAPS.md`, `MOONEN_AUDIT.md`, `SOURCE_LEDGER.md`,
  `LEDGER.md`, `README.md`, `COVERAGE.md` updated.

---

# Changelog — iteration 5 (restricted purity over a DVR; source-ledger files)

This iteration delivers the affine restricted form of Vasiu's purity input
(`Va2_2003.tex` §6.8.1; global purity-of-branch-locus) and adds the ledger/audit
files mandated by the iteration protocol (Sections 15–18).

The project remains `sorry`-free with no `admit`, unsafe declarations, custom
axioms, or `@[implemented_by]`.  Builds under Lean `v4.28.0` / Mathlib `v4.28.0`.
New theorems verify with only `propext`, `Classical.choice`, `Quot.sound`.

## New verified mathematics (`RequestProject/Verified/RestrictedPurity.lean`)

* `dvr_restricted_purity` (Section 19, deliverable 5): over a DVR `R`, a
  module-finite, torsion-free `R`-algebra `S` that is unramified
  (`Algebra.FormallyUnramified R S`) is **finite étale**.  This is the
  codimension-one purity statement over a one-dimensional regular base: the
  closed point is the only codimension-one point of `Spec R`, so "unramified in
  codimension one" is the global unramifiedness hypothesis.  Proof: finite
  torsion-free over the PID `R` ⇒ free ⇒ flat and finitely presented; then
  `Algebra.Etale.of_formallyUnramified_of_flat`.
* `kummerAlgebra_formallyUnramified_of_exponent_zero` (deliverable 6): the
  exponent-zero tame Kummer cover `R[Z]/(Z^ℓ - u)` is unramified over `R`,
  connecting the local Kummer result to the codimension-one unramifiedness
  hypothesis of `dvr_restricted_purity`.
* `kummerAlgebra_finite`: the tame Kummer cover is module-finite (free of rank
  `ℓ`), the finiteness half of the purity input.

The higher-dimensional Zariski–Nagata purity remains a Mathlib gap
(`MATHLIB_GAPS.md`); only the `dim = 1` case is discharged here.

## New ledger / audit files (Sections 15–18)

* `SOURCE_LEDGER.md`: source availability boundary, the transcription target for
  the final theorem (preabelian type, `p ≥ 5`, hyperspecial at `p`, reflex
  field / `O_{E,(v)}`, level and Hecke, connected vs. full, extension property,
  finiteness/smoothness/normality, uniqueness/functoriality), and the verified
  local items.
* `MOONEN_AUDIT.md`: the nine-row Moonen-objection ledger; no row claimed
  resolved (the principal theorem is still `Conditional`).
* `MATHLIB_GAPS.md`: missing infrastructure (purity, normalization, finite
  group-scheme quotients, reductive group schemes, `p`-divisible groups,
  crystals, Serre–Tate, divided-power bridge, towers), with restricted-affine
  status and upstream suitability.
* `DEPENDENCY_GRAPH.md`: module import graph, the verified local dependency
  chain, and an honest statement that `Main.preabelian_conditional` is not yet
  `Verified`-only.

## Scope

Only the restricted (`dim = 1`) purity statement and the local Kummer bridge are
verified.  The global purity/pro-étaleness, ordinary-locus density, and the
remaining `D_l^ℍ` completion stay `Conditional`/`Open`, and the final preabelian
existence theorem remains conditional.

---

# Changelog — iteration 4 (generic lift → DVR extension → finite étale)

This iteration extends the verified §6.8.1 local slice from a *DVR-valued* Kummer
root to a *generic* (fraction-field) root, adds the integral-closure extension
step, and proves **actual finite étaleness** of the residual tame Kummer algebra.
It also refactors the local model (ramification data on components; tame
hypothesis `ℓ` a unit) and corrects the repository's status language.

The project remains `sorry`-free with no `admit`, unsafe declarations, or custom
axioms; the principal new theorems verify with only `propext`, `Classical.choice`,
and `Quot.sound`.  Builds under Lean `v4.28.0` with Mathlib `v4.28.0`.

## Corrected status language (§3)

* The repository now says: **"The local valuation obstruction in Vasiu §6.8.1 is
  formally verified."**  It does **not** claim the tame going-up theorem is
  formally verified.
* "axiom-free" is replaced by: no `sorry`, `admit`, or custom axioms; standard
  Lean/Mathlib principles such as `Classical.choice`, `propext`, and quotient
  soundness may occur.
* The global theorem `tame_going_up` was **renamed**
  `tame_going_up_from_global_purity_inputs` and **moved** to
  `RequestProject/Conditional/GoingUp.lean`; its documentation states that it is
  a final assembly conditional on purity, finite étaleness/pro-étaleness,
  smoothness descent and EP descent.

## New verified mathematics (`RequestProject/Verified/`)

* `IntegralExtension.lean` — `integral_algHom_to_fractionRing_factors` (Priority
  A): every `R`-algebra map from an integral `R`-algebra to `Frac(R)` factors
  uniquely through `R`, because `R` is integrally closed (`integralClosure R K =
  ⊥`).
* `GenericKummer.lean` — `generic_kummer_root_forces_exponent_zero` (Priority B):
  a root `b ∈ Frac(R)` of `b^ℓ = u·π^a` (`0 ≤ a < ℓ`) forces `a = 0`, via Route 1
  (the root is integral over `R`, hence in `R`, then the DVR theorem).
* `KummerEtale.lean` — `kummerAlgebra_isEtale_of_exponent_zero` (Priority D):
  `R[Z]/(Z^ℓ - u)` is finite étale (`Algebra.Etale`) when `u` and `ℓ` are units,
  via a `StandardEtalePair` Bézout identity between `f` and `f'` and transport
  along an algebra isomorphism.
* `LocalGoingUp.lean` — `local_kummer_going_up` (§10, the completion standard):
  over concrete rings, a generic lift over `Frac(R)` ⇒ `a = 0` ⇒
  `R[Z]/(Z^ℓ - u·π^a)` is finite étale.

## Refactored local model (`RequestProject/Kummer.lean`)

* `ramificationIndex*` renamed to `kummerValueGroupIndex*` (§9): it is the
  *expected Kummer value-group index* computed from `(ℓ, a)`, not a ramification
  index of a constructed extension.  The value-group computation
  (`kummerValueGroupIndex_eq = ℓ/gcd(ℓ,a)`) is retained as an arithmetic lemma.
* `LocalKummerData` (Priority C, §7): the ramification exponent and Kummer unit
  are attached to **components** (`exponent : Comp → ℕ`, `uAt : Comp → R`); the
  tame hypothesis `hℓ_unit : IsUnit (ℓ : R)` is a field; component lifting is
  supplied in its faithful *generic* form (`hCL_generic`, a root over `Frac(R)`).
  The artificial `constant_on_component` hypothesis is removed.
* `no_vertical_ramification` now derives per-component unramifiedness from generic
  lifts via `Verified.generic_kummer_root_forces_exponent_zero`;
  `componentKummerAlgebra_etale` connects exponent-zero to *actual* finite
  étaleness via `Verified.local_kummer_going_up`.

## Examples (`RequestProject/Examples.lean`, §13)

* Genuinely non-vacuous tests over the actual DVR `ℤ_[5]`: contradiction of a
  generic root of `z³ = 5²`; non-existence of a generic root of `z² = 5`; finite
  étaleness of `ℤ_5[Z]/(Z³ - u)` for a unit `u`; and `¬ IsUnit (5 : ℤ_[5])`
  (so `Z⁵ - u` cannot be given the tame hypothesis — the prime-to-`p` condition
  is correctly encoded).
* The end-to-end going-up instantiation is explicitly labelled a
  *dependency-chain wiring test*.

## Documentation

* `README.md` — corrected status, dependency graph, directory classification.
* `LEDGER.md` (new) — source ledger for the global ordinary-locus completion
  (monograph §§8.2.2–8.2.4), noting the monograph is not among the supplied files.
* `COVERAGE.md` — iteration-4 audit, `#print axioms`, missing infrastructure.

# Changelog — iteration 3 (the §6.8.1 local Kummer valuation slice)

This iteration formalizes the **arithmetic heart of Vasiu, `Va2_2003.tex`,
Lemma 6.8.1**: a DVR-valued solution of the Kummer equation `bᐟ = u·πᵃ`
(`u` a unit, `π` a uniformizer, `0 ≤ a < ℓ`) forces `a = 0`.  Crucially, it
**removes** the question-begging hypothesis `LiftsToCover x → UnramifiedAt x`
from the going-up dependency chain and replaces it by this *proved* implication.

The project remains `sorry`-free and axiom-free (only `propext` /
`Classical.choice` / `Quot.sound`), builds under Lean `v4.28.0` with Mathlib
`v4.28.0`, and the key theorem verifies with exactly those three standard axioms.

## Mathematical progress (new proofs over concrete objects)

### `RequestProject/Verified/KummerValuation.lean` (new)

Over an abstract `IsDiscreteValuationRing R`, using Mathlib's genuine additive
valuation `IsDiscreteValuationRing.addVal`:

* `kummer_addVal_relation` — the valuation identity `ℓ · v(b) = a` derived from
  the Kummer equation (`addVal_pow`, `addVal_def'`).
* `kummer_specialization_forces_exponent_zero` — **the core §6.8.1 theorem**:
  `bᐟ = u·πᵃ` with `u` a unit and `0 ≤ a < ℓ` (`ℓ > 0`) forces `a = 0`.  Proof:
  `ℓ·v(b) = a` with `v(b) ∈ ℕ` gives `ℓ ∣ a`, so `0 ≤ a < ℓ ⇒ a = 0`.
* `no_dvr_root_of_pos_exponent` — its contrapositive: for `0 < a < ℓ` there is no
  DVR-valued root (Vasiu's "no surjection `Spec R₁ ↠ V₀`").
* `no_sqrt_unit_mul_uniformizer` — the **quadratic test case** `b² = u·π`
  (Vasiu's simplest example): the parity obstruction `2·v(b) = 1` has no solution.
* `kummerPoly`, `root_of_algHom`, `kummer_algebra_map_forces_exponent_zero` — the
  **algebra-map reformulation**: an `R`-algebra map
  `R[Z]/(Zᐟ - u·πᵃ) → R` (a `V₀`-valued point of the local Kummer algebra)
  forces `a = 0`, via the universal property of `AdjoinRoot`.

### `RequestProject/Kummer.lean` (rewritten component section)

* `LocalKummerData` now carries a **concrete discrete valuation ring `R`**, a
  uniformizer `π`, and a unit `u`.
* `LocalKummerData.expoAt_eq_zero_of_root` / `unramifiedAt_of_root` — a DVR-valued
  root of the local Kummer equation forces the local exponent to vanish, hence
  trivial ramification; proved by calling the core §6.8.1 theorem.
* `component_lift_forces_zero_exponent` — the restricted component-lift statement
  requested for the iteration, consuming only the *existence of a root*.
* `no_vertical_ramification` — **rewritten**: the hypothesis
  `lift_unramified : LiftsToCover x → UnramifiedAt x` is **deleted**.  Component
  lifting now supplies an actual DVR-valued root `b` of `bᐟ = u·π^(expoAt x)`;
  unramifiedness is *derived* through
  `Verified.kummer_specialization_forces_exponent_zero`.
* The value-group ramification-index machinery (`ramificationIndex`,
  `ramificationIndex_eq`, `ramificationIndex_eq_one_iff`, …) is retained; it
  supplies the bridge `a = 0 ⇒ ramification index = 1`.

### `RequestProject/GoingUp.lean` and `RequestProject/Main.lean`

* `tame_going_up` and `preabelian_conditional` are re-typed over the DVR-carrying
  `LocalKummerData R`, take the root-providing component-lifting hypothesis, and
  **no longer accept any `LiftsToCover → UnramifiedAt` argument**.  Their proofs
  call the rewritten `Kummer.no_vertical_ramification`.  The residual geometric
  inputs (`smooth_of_unramified`, `ep_of_unramified`) remain, keyed on the
  *proved* unramifiedness.

### `RequestProject/Examples.lean` (rewritten)

* Non-vacuous examples over the **actual DVR `ℤ_[5]`** (`PadicInt`): no square
  root of `5`; impossibility of `b³ = u·5²`; impossibility of an
  `ℤ_[5]`-algebra map `ℤ_[5][Z]/(Z³ - 5²) → ℤ_[5]`.
* A concrete `LocalKummerData ℤ_[5]` with `no_vertical_ramification` applied,
  supplying an explicit root `b = 1`.
* An end-to-end `tame_going_up` instantiation, witnessing that the §6.8.1
  valuation theorem is invoked by the going-up conclusion.

## Organization

* New `RequestProject/Verified/KummerValuation.lean` (fully proved, concrete).
* New `RequestProject/Open/OpenProblems.lean` — precise, **unproved** statements
  of the remaining items (noncompact `D_l^ℍ` lifting, §4.3.10 tensor
  reductivity, §§5.4 filtered-crystal fixed points, complete good Hodge covers),
  labeled `Open` and used by nothing.

## Refactoring only (no mathematical content)

* Docstrings updated across `Kummer.lean`, `GoingUp.lean`, `Main.lean` to cite
  `Va2_2003.tex` §6.8.1 and to describe the removed hypothesis.
* Signatures of `tame_going_up` / `preabelian_conditional` adjusted to carry the
  DVR; no conclusions weakened.

## Unchanged from earlier iterations

Framework uniqueness/recognition, the tensor/bridge/deformation packages, the
good-Hodge-cover and downward-descent assemblies, the affine descent core
(`AffineDescent.fixedSubring_isIntegral`), and the type hierarchy are unchanged;
see `COVERAGE.md` for their precise status.

## Conditional completed-local theorem run (2026-07-15)

- Added `GSTCompletedLocalBaseData.isStrictlyHenselian`, `baseMap_faithfullyFlat`, and `evaluation_comp_baseMap`; the conditional local argument now explicitly works from arbitrary completed-base data rather than awaiting its geometric adapter.
- Strengthened `HeightOneLocalizationDVRPackage` by requiring `UniqueFactorizationMonoid R`.
- Added the narrow standard `CompletedNormalizationPackage` (finite integral map to a normal algebra; no invariant, transitivity, quadratic, or étale conclusion).
- Proved `isInvariant_baseChange_of_card_isUnit` by Reynolds averaging and its order-two specialization.
- Constructed `completedAdjacentAction` and proved its pure-tensor formula.
- Proved `factorIndexAction_isPretransitive` directly from invariant orbit idempotents and `factorIndex_card_eq_one_or_two` from transitivity and cardinality two.
- Proved split-factor and trivial-action equivalences with the base, plus their étaleness consequences.
- The abstract completed-cover theorem is not yet assembled. The next exact interface issue is equivariant comparison between the completed tensor algebra and its finite normal completed normalization: the current normalization package intentionally does not yet provide extension of the quotient action or a generic-fibre comparison from which the normalized invariant-ring identity can be proved.

## Target M — Scheme 4: prime-to-`p` Hecke action and finite-level integral models
- New `RequestProject/Conditional/FiniteLevelIntegralModels.lean`
  (`VasiuICM.FiniteLevel`): actual compact open levels (`CompactOpenSubgroup`, proved
  closed under intersection), actual automorphism group over the base (`AutOver`), actual
  action (`HeckeAction`), actual finite-level quotients characterized by their universal
  property (`IsFiniteLevelQuotient`, `FiniteLevelQuotient`, `FiniteLevelSystem`) with
  derived structure morphisms, derived transition morphisms and derived uniqueness, and
  Vasiu's smoothness condition [Va3, 3.2.3 2)] with Mathlib's actual `Smooth`,
  `LocallyOfFiniteType`, `QuasiCompact`, `Etale`, `IsFinite`, `Surjective`.
- New `RequestProject/Conditional/HeckeEquivariantICM.lean` (`VasiuICM.HeckeICM`):
  actual base change of the action, actual induced generic-fibre action with proved
  equivariance and uniqueness, `EquivariantIntegralCanonicalModelData` consuming the
  Scheme-3 geometric core, the finite-étale-tower / pro-étale bridge, and the proved
  equivariant uniqueness theorem `equivariant_icm_uniquely_isomorphic`
  ([Va3, 3.2.4] + [Va3, 3.2.3 1′)]).
- Nonvacuity: constructed quotients (trivially acting level; trivial level for an
  arbitrary action), a nontrivial family of actions by algebra automorphisms of an affine
  model, and a full `EquivariantIntegralCanonicalModelData` over `ℤ_[5]`.
- Report: `HECKE_EQUIVARIANT_ICM_IMPLEMENTATION_REPORT.md`.

## M-CRYS 6B — intrinsic universal vector extension; dual-abelian quarantine (2026-08-17)
- `RequestProject/Crystalline/AbelianUniversalVectorExtension.lean` rewritten: the
  source-facing existence boundary `AbelianSchemeUniversalVectorExtensionExists A` is now
  intrinsic in `A` (definitionally the Messing carrier boundary), and `E(A)`,
  `universalVectorKernel`, `universalVectorKernelModule`, `dMessingAbelianUVE`, the
  base-change statement and the dual Lie sequence no longer take any dual-abelian-scheme
  datum.
- New `RequestProject/Crystalline/DualAbelianQuarantine.lean`: the under-determined dual
  datum, renamed `Quarantine.DualAbelianSchemeCandidateDatum`, with proved evidence that it
  carries no duality information; the comparison-only target
  `UniversalVectorKernelOmegaDualComparison` and the Hodge sequence with `Lie(A^∨)` as its
  terminal term, both premised on a genuine duality predicate the project does not supply.
- New guards `RequestProject/Audit/AbelianUVEIntrinsicGuards.lean` and hostile test
  `RequestProject/Audit/AbelianUVEHostileTest.lean`; `AbelianUVEGuards.lean` and
  `scripts/check_abelian_uve.sh` retargeted.
- Report: `INTRINSIC_ABELIAN_UVE_BOUNDARY_REPORT.md`.

## M-CRYS 6G — the representing vector group, built from an actual module (2026-08-19)
- New `RequestProject/Crystalline/ModuleVectorGroup.lean`: the actual vector group
  `V(M) = Spec Sym_R(M)` of an arbitrary `R`-module, constructed as an actual commutative
  group scheme over `Spec R` from its proved functor of points
  `Hom_{Spec R}(Y, V(M)) ≃ Hom_R(M, Γ(Y, O_Y))`; the group law is proved to be the addition
  of points (`toPts_mul`, `toPts_one`).
- New `RequestProject/Crystalline/ModuleVectorGroupFree.lean`: for a module with an actual
  finite basis, the proved isomorphism of group schemes `𝔸(n; Spec R) ≅ V(M)`
  (`ModuleVectorGroup.affineSpaceGroupIso`), hence `V(M)` is an actual vector group
  (`isVectorGroup_moduleVectorGroup`) and an actual `LocallyFreeVectorGroup (Spec R)`
  (`locallyFreeVectorGroupOfBasis`).  This is the module-to-vector-group constructor.
- New `RequestProject/Crystalline/AbelianExtVecH1Representation.lean`: the narrow
  classification interface `ExtVecNaturalRepresentationLF` phrased with the project's
  actual classifier `ExtVecClassLF`, the Yoneda step producing an **actual**
  `VectorExtensionByGroup A K` from the universal class, and the bridges to rounds 6E/6F
  up to `AbelianSchemeUniversalVectorExtensionExists`.
- New `RequestProject/Crystalline/AbelianExtVecH1FreeModule.lean`:
  `RelativeH1FreeModuleDatum`, in which the representing object is the *constructed*
  vector group `V(N)` of an actual finite free module, and
  `abelianSchemeUniversalVectorExtensionExists_of_h1FreeModule`.
- New guards `RequestProject/Audit/AbelianExtVecH1Guards.lean` (actual vector group,
  actual Messing extension, actual classifier; no global-freeness bridge, dual abelian
  candidate, `Hom`-into-Witt candidate, `ω_{A^∨}` comparison or universality hypothesis;
  standard axioms only).
- Audit: `ABELIAN_VECTOR_EXTENSION_H1_SOURCE_AUDIT.md` (7 audited items, Mathlib census,
  remaining boundary).  No new `sorry`, `axiom`, `native_decide` or `@[implemented_by]`.

## Fixed modular model-geometry boundary (this round)

- New `RequestProject/Vasiu/StandardModularFixedModelBoundary.lean`: an actual
  `ModelGeometryBoundary boundary`, `modularModelGeometryBoundary p hp`, whose generic
  Shimura variety at the modular reflex prime is the **fixed rational fine level-three
  modular scheme** over the arithmetic generic base
  (`StandardModularLevelThreeGenericScheme.fixedGenericShimuraVariety`), and the arithmetic
  base itself at every other reflex prime.  All four clauses are constructed:
  * `modularGenericShimuraVariety_testClass` — the interpretation carries the smooth
    healthy-regular class of its own arithmetic base;
  * `primeDatum_eq_of_liesOver` — every reflex field of the modular Shimura boundary is the
    one computed field, so the lying-over relation of a finite map of modular Shimura
    quadruples forces equality of the two prime records;
  * `fractionRingHom_self`, `specMap_fractionRingHom_self` — the induced arithmetic base map
    is then the identity of the generic base;
  * `baseChangeMapOfPrimeEq`, `selfBaseChangeMap` — Deligne functoriality, with the
    comparison morphism an isomorphism onto the pullback, hence integral.
- `modularModelGeometryBoundary_hasComplexUniformization` — anti-vacuity: at the exact
  production index the interpretation is the level-three scheme carrying the proved complex
  uniformization at `H_p K^p(3)`; contrast
  `StandardModularBaseModelObstruction.emptyGenericBoundary`.
- `modularIntegralLevelThreeModel_isICM` — at this fixed boundary the actual integral fine
  level-three model over `Spec O_(v)` **is** an integral canonical model.  Smoothness,
  surjectivity and the generic-fibre identification are proved; the only retained input is
  the narrow classical extension property [Va3, 3.2.3 3)]
  (`StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty`), stated at
  the already fixed model, base and test class.  This is precisely the statement that
  `StandardModularBaseModelObstruction.not_forall_exists_baseModel` shows to be unprovable
  while the boundary remains a parameter.
- `RequestProject/Vasiu/M1Production.lean`: new `fixedModularBaseModel_isICM` and
  `fixedModularTransferData`.  The production transfer carrier no longer takes the
  model-geometry boundary `B`, the base integral model `baseModel`, or `baseModel_isICM`;
  its remaining inputs are `five_le_p`, the SGA3 central isogeny, the level-three extension
  property, the finite-level tower, and Va3 6.1.2's two deep cover clauses at the internally
  constructed cover normalization.
- Scope: the fixed interpretation depends on the arithmetic base only (it is level-blind),
  so cover, adjoint and target indices at the modular reflex prime receive the same fixed
  modular scheme; it is not a canonical-model functor for all Shimura data.  No source field
  of `Va3Lemma623SourceData` is claimed, no tower and no transfer nontriviality is claimed.
  All new declarations depend only on `[propext, Classical.choice, Quot.sound]`.

### Follow-up in the same round: functoriality is an isomorphism, and `C` at the fixed boundary

- `StandardModularFixedModelBoundary.selfBaseChangeHom_isIso`,
  `transportBaseChangeMap_hom_isIso`, `baseChangeMapOfPrimeEq_hom_isIso`,
  `modularModelGeometryBoundary_functoriality_hom_isIso`: Deligne functoriality of the fixed
  modular boundary is always an **isomorphism**, because a finite map of modular Shimura
  quadruples relates two equal reflex primes.
- `StandardModularFixedModelBoundary.isIso_pullbackLift_of_isIso`: base change of an
  isomorphism of cospan legs is an isomorphism.
- `M1Production.genericComparisonOverExtension_isIso_of_fixedBoundary`: consequently, for
  every transfer datum over the fixed boundary, Va3's generic comparison morphism over the
  reflex-generated Galois base is an isomorphism.
- `M1Production.fixedModularVa3GenericComponentComparison`: Va3 6.2.3's component-comparison
  field `C` at the fixed boundary.  Two of the three earlier inputs are discharged (no
  boundary is chosen; the `IsIso` instance is now a theorem); the remaining input is Va3's
  own choice of a connected component of the target generic scheme together with its
  geometric connectedness over the generic base.  Note that Va3 himself performs the
  component comparison over `K₀ = Frac(W(𝔽̄_p))`, which is the base carried by the
  constructed comparison datum.
