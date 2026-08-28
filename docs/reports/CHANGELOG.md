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
