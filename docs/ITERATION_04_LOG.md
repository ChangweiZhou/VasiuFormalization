# Iteration 4 log

Started 2026-09-26, after iteration 3 closed with the recursive tower `Y(3ⁿ⁺²)` over `Y(9)`
(`docs/ITERATION_03_LOG.md`).

## Plan

Lane T (corrected transfer path), first:

1. **Retype `CorrectedPreabelianTransferData`.** Replace the old finite-level-EP fields
   `baseModel_isICM`, `coverModel_isICM` (`B.IsIntegralCanonicalModel`, which asserts the
   extension property at a finite level) with the corrected predicates:
   - base: `B.IsFiniteLevelOfICM` (finite-level geometry plus an all-level pro-étale cover
     with the extension property);
   - cover: `B.IsFiniteLevelModel` (geometry only). Its all-level extension property is
     derived from the base by `TransferCoverFromBase` (Va3 3.2.3.1 5)).

   Producers keep compiling through `IsIntegralCanonicalModel.toIsFiniteLevelOfICM` /
   `toIsFiniteLevelModel`. The point is that the transfer structure no longer demands the old
   predicate.
2. Remove or re-route the three single-object EP theorems derived from the old fields:
   `baseModel_extensionProperty`, `coverModel_extensionProperty`,
   `baseModelOverTargetPrime_extensionProperty`.
3. `ofGeometry` targets the corrected witness end to end.

Then:
* `descendedStabilizerAction` without component EP;
* corrected Remark 3.2.15;
* quasi-compactness in the finite-level predicate.

Later lanes: the Hecke action on the tower; the `Sh_{K(3ⁿ)}` comparison (K-CERT).

## Progress

### T1 — `CorrectedPreabelianTransferData` retyped

The old fields `baseModel_isICM` / `coverModel_isICM` (`B.IsIntegralCanonicalModel`, i.e.
extension property at the finite level) are gone.

**New fields** (the generic isomorphisms are data, not hidden in an `∃`, so producers keep
the definitional equalities their proofs rely on):

* `baseGenericIso`, `baseModel_isSmoothIntegralModel` — finite-level geometry of `M`;
* `baseModel_allLevelEP` — a pro-étale all-level object over `M` has the extension property
  ([Va3, 3.2.3], the corrected clause);
* `coverGenericIso`, `coverModel_isSmoothIntegralModel` — finite-level geometry of `M₁`
  (its all-level EP is a theorem: `TransferCoverFromBase.coverModel_isFiniteLevelOfICM`).

**Derived theorems:** `baseModel_isFiniteLevelOfICM`, `coverModel_isFiniteLevelModel`.
`ModelGeometryBoundary.IsFiniteLevelModel` / `IsFiniteLevelOfICM` moved into the core module.

**The old finite-level EP is now explicit where it is used.**

* `BaseFiniteLevelEP` / `CoverFiniteLevelEP` are named `Prop`s.
* `baseModel_extensionProperty`, `coverModel_extensionProperty`,
  `baseModelOverTargetPrime_extensionProperty` and `sourceModel_isICM` take them as hypotheses.
* `SourceExtensionData` gains the field `sourceEP`; `sourceEP_of_coverEP` is the old derivation.

**What still needs it (the measured gap).** The Va3 6.2.3 component step in
`Va3ComponentNormalization` threads `hEP : D.BaseFiniteLevelEP` through about 40 declarations:

* the integral Hecke action on the ambient model (`baseIntegralAction`);
* `ambientModel_isICM`, the compact-quotient maps to the ambient model;
* the strict-henselian component comparison (`Va3StrictHenselianCompactQuotientComponentComparison`);
* Remark 3.2.15 (`Va3Remark3215CompactLevelOpenClosed`) and the generic closed embedding;
* and hence `va3Lemma623TransferTheorem`.

`Va3Lemma623SourceData` has the new field `hEP`.  Replacing that field by the all-level
extension property is the open step of the corrected transfer path.

**Producers.** The modular productions derive the old EPs from their own (old) ICM inputs as
theorems (`transferData_baseEP`/`_coverEP`, `fixedModularTransferData_baseEP`/`_coverEP`,
`heckeModularTransferData_baseEP`/`_coverEP`), so their public signatures are unchanged, apart
from the explicit `hEP`/`hEPc` arguments of the generic modular source-data producers.

**Build.** The focused cone (every module that mentions the transfer data or its `hrestrict`
terms, plus downstream importers) builds with `ALL OK`.  The prime-to-`p` production inputs
(`ActualModularProductionInput`) keep their own old-ICM fields; only
`CorrectedPreabelianTransferData` was retyped.

### Review after T1

Two finite-level EP residuals remain, not one: `Va3Lemma623SourceData.hEP` (ambient `M`) and
`SourceExtensionData.sourceEP` (base change of the finite cover `M₁`).  Merely replacing `hEP`
by the all-level EP is too small a step: `HasAllLevelCoverWithEP` does not record the generic
identification, the prime-to-`p` action or its equivariance.  T2 therefore introduces an
all-level source structure carrying the genuine action and re-levels the component chain on it,
removing both residuals.

### T2a — the all-level ambient object with its genuine action

`Conditional/AllLevelHeckeSource` (standard axioms only):

* `FiniteLevel.IsFiniteLevelQuotient.normalizerAction`: for any quotient `π : 𝓜 → 𝓜/K`, the
  normalizer of `K` acts on `𝓜/K` over the base, and `π` is equivariant
  (`proj_normalizerAction`).  Pure descent through the universal property.
* `ICMGeometry.AllLevelHeckeSource T f Γ`: an all-level object `𝓜 → M` which is healthy regular
  with the extension property, carries the generic `Γ`-action, and has `M` as its quotient by
  a level `K`.
* `AllLevelHeckeSource.action`: the integral `Γ`-action on `𝓜`, derived from the generic one
  by the **all-level** extension property.
* `AllLevelHeckeSource.finiteAction`, `proj_finiteAction`: the normalizer of `K` acts
  integrally on the finite model `M`, with no finite-level extension property.

**Diagnosis recorded for T2b.**  `Va3FiniteAdelicMapCompatibility.baseGenericAction` asks for an
action of the whole group `G(𝔸_f^p)` on the generic fibre of the *finite* ambient model.  The
natural Hecke action does not exist there (`g` maps `Sh_K` to `Sh_{gKg⁻¹}`); only the normalizer
of the level acts.  So the field `P` is a third wrong-level input, alongside `hEP` and
`sourceEP`.  The translated component maps `C_p → M` (`translatedDescendedToAmbient`) must
therefore be built through `𝓜`: the component has to be taken in the all-level object, with the
finite level reached as the quotient.  That is T2b.

### Plan after T2a

(A close note was committed at this point by mistake, while the user had asked to continue; the
cycle was continued and is closed at the end of this log.)

Remaining wrong-level inputs of the Va3 6.2.3 chain: `hEP`, `sourceEP`, `P.baseGenericAction`.
T2b moves the component to the all-level object:

1. `Va3FiniteGaloisBase.sourceModel` := base change of the all-level cover `𝓜₁`, so `sourceEP`
   follows from `sourceEP_of_coverEP` applied to the legitimate all-level EP;
2. `descendedComponent_smooth` (18 uses) → healthy regularity; finite type only for `C_p/𝒽₀`;
3. `P` and `hEP` → `AllLevelHeckeSource` on the ambient model; translated maps through `𝓜`;
   compact-kernel invariance by separatedness (`Va3ComponentKernelInvariance`).

### T2b, step 1 — the source model is the all-level cover; `sourceEP` is a theorem

* `CorrectedPreabelianTransferData` gains the all-level Hodge-cover object as data:
  `coverAllLevel : AllLevelCoverWithEP … coverModel.structureMorphism`, with
  `coverAllLevel_healthy` (𝓜₁ is a healthy regular test scheme) and `coverAllLevel_integral`.
* New D-level objects: `coverAllLevelModel`, `coverAllLevelToBase = proj ≫ ν`,
  `coverAllLevelOverTargetPrime`, `coverAllLevelToBaseOverTargetPrime` (+ pullback square,
  integrality).
* `Va3FiniteGaloisBase.sourceModel` and the strict-henselian `sourceModel` are now base changes of
  `𝓜₁`, not of the finite `M₁`; the source-component chain maps through `𝓜₁ ⟶ M`.
* **`SourceExtensionData.sourceEP` is no longer an input**: it is the theorem
  `SourceExtensionData.sourceEP`, the base change of `𝓜₁`'s all-level extension property.
  `sourceEP_of_coverEP` and the `hEPc`/`CoverFiniteLevelEP` arguments of the modular producers
  are gone.
* The old smoothness/ICM lemmas of the source model (`sourceModel_smooth`, `sourceModel_isICM`,
  strict-henselian versions) are removed; `sourceModel_healthy` replaces them.
* **New explicit residual**: `Va3SourceIntegralComponent.sourceComponent_smooth` (and the same
  field in `Va3GaloisComponentDescentDatum`).  Finite type and smoothness of the selected
  component are not true at all levels; in Va3 6.2.3 they belong to `𝒞_p/ℋ₀`.  Everything that
  consumed smoothness of `C''_p`/`C_p` (descended smoothness, stabilizer action via
  `extendGenericAction`, finite type of `descendedToAmbient`, normalization-identity lemmas) now
  rests on this one field.
* Modular productions: their all-level cover is the identity (`IsIso coverAllLevel.proj`
  instances on `modularTransferData`, `fixedModularTransferData`, `transferData`,
  `heckeModularTransferData`); their finite-level facts are transported along it
  (`allLevelIso`, `allLevelIso_inv_proj`).  They still feed old ICM inputs.

Focused cone: `ALL OK`.

Remaining wrong-level inputs: `hEP` (ambient finite EP), `P.baseGenericAction` (full-group action
at finite level), `sourceComponent_smooth` (finite type of the all-level component).  Next: move
the finite-type consumers to the compact quotient `𝒞_p/ℋ₀`, and the ambient action to
`AllLevelHeckeSource`.

### Build time

`CorrectedPreabelianTransferSourceData.lean` (8000 lines, ~10 min) is split into a chain of six
modules; the original name is the last part, so importers are unchanged:
`CorrectedPreabelianTransferBase` → `CorrectedPreabelianTransferDataCore` →
`Va3GaloisBaseSourceModel` → `Va3SourceIntegralComponentCore` →
`Va3GaloisComponentDescentCore` → `CorrectedPreabelianTransferSourceData`.

Profiling showed ~75% of that time was the kernel checking two proofs:

* `componentSemilinearMap_mul` (~400 s): a proof stated as `f ≫ (i ≫ s) = …` was used where
  `(f ≫ i) ≫ s = …` was expected; the kernel proved associativity of scheme composition by
  unfolding.  Stating it with the expected bracketing: < 0.2 s.
* `descendedTargetGenericComparison_toAmbient` (~44 s): a `change` across an `Iso.trans` chain;
  replaced by `simp only [..., Iso.trans_hom, Iso.symm_hom, Category.assoc]`: < 0.5 s.

Core chain from scratch: ~3.5 min (parts 21–49 s).  Whole affected cone (170 modules) with three
parallel jobs: 33 min wall (was ~67 min serial).  Remaining slow modules: the kernel `decide`
checks of levels 9 and 27, and elaboration of `keyA`/`keyB` in
`StandardModularActualProductionProjection` (~4 min).

### T2b, step 2 — `hEP` leaves the Va3 6.2.3 chain

The chain used the pair `hrestrict`, `hEP : D.BaseFiniteLevelEP` at exactly four places:

1. `baseIntegralAction` — the integral ambient action, extended from `P.baseGenericAction` by the
   finite-level EP;
2. `baseIntegralAction_generic` — its generic restriction;
3. `ambientModel_isICM` — an old ICM witness of `M_{O_(v₂)}`, used only as an *index* of
   `Va3Remark3215CompactLevelOpenClosed` (none of its fields used it);
4. `descendedToAmbient_compact_invariant` — **uniqueness** of maps into `M_{O_(v₂)}`.

Changes (`Conditional/Va3ComponentNormalization`, `Va3ComponentKernelInvariance`):

* **`Va3AmbientIntegralData P`**: exactly what the chain uses of the ambient model — `action`
  (an integral action of `P.baseAmbientGroup` on `M_{O_(v₂)}`), `action_generic` (it restricts to
  `P.baseGenericAction`), and `hom_ext` (maps from smooth test schemes into `M_{O_(v₂)}` are
  determined by their generic fibres).
* Constructors: `ofFiniteLevelEP` (the old derivation, for producers that carry the old
  predicate); `hom_ext_of_isSeparated` (uniqueness from separatedness of the finite-level model
  and the DVR base — true for real data, [Va3, 3.2.3.1 2)]); `ofIsSeparated` (the whole input from
  an integral action alone).
* Every `(hrestrict …) (hEP : D.BaseFiniteLevelEP)` binder pair of the chain became
  `(J : Va3AmbientIntegralData P)`; `Va3Lemma623SourceData` has the field `J` instead of
  `hrestrict`, `hEP`.
* `ambientModel_isICM` is deleted and `Va3Remark3215CompactLevelOpenClosed` no longer takes the
  ambient ICM index.  The conditional derivation `va3Remark3215CompactLevelOpenClosed_of_icm`
  keeps an ambient ICM witness as its own explicit hypothesis.
* Producers: the actual production supplies `M.va3AmbientData` (from its own old base ICM); the
  fixed modular and Hecke producers pass `Va3AmbientIntegralData.ofFiniteLevelEP …`.  For the
  conditional Remark 3.2.15 derivation it supplies the old ambient witness `M.va3AmbientICM`
  itself.  The three `*_coverEP` lemmas of T1 became dead and were removed.

**Result.**  No declaration of the Va3 6.2.3 component chain (`Conditional/Va3*`) mentions
`BaseFiniteLevelEP`, `CoverFiniteLevelEP` or `hrestrict` any more; the finite-level extension
property of the base and cover models occurs only in the constructor `ofFiniteLevelEP` and in the
producers' own old inputs.  (The output side still has a finite-level EP input, the
compact-quotient EP descent `T`; see the close below.)

**Verification.**  Every module downstream of this cycle's changes (reverse-dependency closure,
229 modules; `R6Regression`/`R7Regression` excluded as reserved) builds: `ALL OK`.

## Close

Iteration 4 closed on 2026-09-28.  Roadmap gates: **0 / 17** (unchanged).

Delivered:

* **T1** — `CorrectedPreabelianTransferData` no longer demands finite-level EP; the base carries
  the all-level EP, the cover's is derived by relative normalization.
* **T2a** — `AllLevelHeckeSource`: all-level object with its genuine action; normalizer descent.
* **T2b.1** — the Va3 6.2.3 source model is the base change of the all-level cover `𝓜₁`;
  `sourceEP` is a theorem.
* **T2b.2** — `hEP` replaced by `Va3AmbientIntegralData` (action + uniqueness); uniqueness is
  honest from separatedness.
* **Build time** — the 8000-line core split into six modules; two kernel hotspots fixed (about
  440 s → under 1 s); the affected cone builds in about 33 minutes with three jobs.

The review's success criterion for the round — `Va3Lemma623SourceData.hEP` and
`SourceExtensionData.sourceEP` gone as finite-level EP assumptions — is met.

**Remaining wrong-level inputs** (iteration 5):

1. *Finite-level group actions*: `P.baseGenericAction` and `J.action` (the whole prime-to-`p`
   group acting on the finite ambient model), and on the target side
   `H.ambientGenericAction` (acting on the finite-level target Shimura variety).  Only the
   normalizer of the level acts at finite level.  Fix: translations through the all-level
   ambient `𝓜` (`AllLevelHeckeSource`), with a map `𝓜₁ ⟶ 𝓜` and the descended component mapped
   into `𝓜`; the finite level reached by the quotient.
2. *Finite type of the all-level component*: `Va3SourceIntegralComponent.sourceComponent_smooth`.
   Fix: move its consumers (descended smoothness, `descendedToAmbient` finite type,
   normalization-identity lemmas, stabilizer action via `extendGenericAction`) to the compact
   quotient `𝒞_p/ℋ₀` and to healthy regularity.
3. *Output side*: `Va3CompactQuotientExtensionPropertyDescent` (EP of the finite compact
   quotient) and the old-ICM conclusion `targetNormalizationModel_isICM` of the transfer theorem.
   Fix: state the conclusion with the corrected predicate (`IsFiniteLevelOfICM`), with the EP
   carried by the all-level target.

Also open: corrected Remark 3.2.15 at the all-level object, quasi-compactness in the finite-level
predicate, the Hecke action on the tower, and the `Sh_{K(3ⁿ)}` comparison (K-CERT).

**Estimate.**  For smooth-class M1, about **11–22 substantial cycles** (was 11–23): the transfer
EP repair is done, but the three items above are one to three cycles of re-leveling, and the
dominant uncertainties are unchanged — the full adelic Hecke action and quotient semantics, the
identification of the explicit tower with the Shimura tower, and the smooth-class EP
(Néron–Ogg–Šafarevič) route.

