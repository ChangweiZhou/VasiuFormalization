# K-CERT round report — refactoring towards the normalization-first route

This round answers the roadmap change: stop treating "construct every principal
finite level, then take the inverse limit" as the primary constructor of the
full prime-to-`p` object, and re-audit the repository against Vasiu's later
order of construction

1. Siegel/Mumford prime-to-`p` integral moduli object;
2. relative normalization of the Hodge-type generic object in it;
3. regularity / formal smoothness of that normalization;
4. extension property of the **full** object;
5. full prime-to-`p` Hecke action;
6. only afterwards: smooth finite-type quotients below a small level, finite
   étale transitions, pro-étale cover of one finite quotient.

Everything listed as "KEEP" in the roadmap is untouched: no file of the previous
rescue round was modified, and the corrected Va3 6.2.3 machinery, the ambient
pair and Milestones 1–3 were not reopened.

---

## Part A — source-facing census of the normalization-first route

Legend for "exact gap": what a normalization-first construction would still need.

| Vasiu construction step | existing Lean producer | exact gap | current wrong/reversed dependency |
|---|---|---|---|
| A1 ambient Siegel/Mumford prime-to-`p` moduli model | `StandardModularIntegralLevelThreeProduction.modularIntegralLevelThreeModel` (integral **level-three** model over `Spec O_(v)`, with `genericFibreIsoFixed`, smoothness and surjectivity theorems used by `StandardModularActualPrimeToPTower`); `Crystalline/AbelianSchemeCore.lean` (abelian-scheme notion); `Vasiu/ActualHodgeSiegelCarrier.lean` | **No full prime-to-`p` Siegel/Mumford model exists.** What exists is one *fixed finite level* (level three) of the modular (elliptic) moduli problem, and a *carrier projection* (`ActualHodgeSiegelCarrier`) which bundles group/embedding/lattice/integral-model data but is **not** a moduli scheme. There is no prime-to-`p` ambient moduli scheme to normalize in. | The prime-to-`p` ambient object is currently produced only as `FullPrimeToPICM.model`, i.e. as a *field of the carrier*, whose EP is then derived from the inverse limit. |
| A2 actual Hodge generic object | `StandardModularActualGenericBoundary.actualModularBoundary`, `StandardModularExactGenericPackage.exactModularGenericPackage`, and the Hodge-cover generic Shimura variety `B.genericShimuraVariety … (.cover) …` | The exact generic package is available **at a finite adelic level** (`standardModularCoverPrimeToPFiniteAdelicLevel … three`). A prime-to-`p` (level-free) generic Hodge object, as a single scheme, does not exist; it would be a pro-object. | `heckeBoundary` (level-blind) is still referenced in several modules; the level-aware `actualModularBoundary` is the one used by the normalization modules. |
| A3 relative normalization | `Conditional/SchemeNormalization.lean`: `SchemeNormalizationData`, `.normalization`, `.nu`, `.toNormalization`, `.structureMorphism`, `IsNormalizationOfIn`, `IsNormalizationOfIn.unique/.comp_integral_id/.generic_precompose_iso`, `FiniteNormalizationTheorem`, affine charts; `Conditional/ICMBaseChangeNormalization.lean`; `Conditional/ArithmeticSchemeNormalizationFinite.lean`; `Vasiu/StandardModularActualCoverNormalization.lean` with `CoverModelPresentation.toBase_isNormalization`, `exists_iso_coverNormalizationModel`, `coverNormalizationMorphism_isVasiuProEtaleCover`, `coverNormalizationModel_isICM` | The **machinery is complete and constructive** (Mathlib's `Scheme.Hom.normalization` is available, so the normalization is a `def`, not a field). The gap is *what to normalize*: a normalization datum needs an ambient model and a qcqs morphism from the generic object. Both exist at the Hodge-cover **finite** index, neither at the prime-to-`p` index (see A1/A2). | `CoverModelPresentation` is caller-selected; the roadmap asks for the presentation to be derived from the construction. |
| A4 regular / formally smooth / healthy regular | `ICMGeometry.HealthyRegularTestClass` (single boundary, with `healthy_of_smooth` = Faltings); `Conditional/HealthyRegularGenericActionExtension.lean`; `Foundations/SmoothOverRegularBase.lean` (`isRegularRing_of_smooth_over_regular`); `Concrete/FiniteGroupQuotientTorsor.TorsorIsFormallySmooth` | There is **no predicate "regular and formally smooth"** for the full object, and no theorem "regular formally smooth ⟹ healthy regular" beyond the smooth case. Vasiu's certification of `𝒞_p` as a test scheme for its own EP is available only through `T.IsHealthyRegular f` taken as a hypothesis. | The repository correctly refuses to use Mathlib `Smooth` on the full object (`FullPrimeToPICM.not_smooth_model`, `FullAmbientPair.not_smooth_fullStruct`). No defect here. |
| A5 extension property | `ICMGeometry.HasExtensionProperty`, `.exists_extension`, `.hom_ext`, `hasExtensionProperty_of_iso`, `hasExtensionProperty_of_isNormalizationOfIn`, `isIntegralCanonicalModel_of_isNormalizationOfIn`; `ProEtaleExtensionPropertyDescent.hasExtensionProperty_of_levelwise` | `hasExtensionProperty_of_isNormalizationOfIn` only **transports** the EP along "being a normalization"; it takes the EP of the constructed normalization as input. The missing step is "EP of the ambient model + normality of the test scheme ⟹ EP of the normalization". This round isolates exactly that step (Part D). | `FullPrimeToPICM.model_extensionProperty` derives the full EP from `isLimitOfLevels` + `levelwiseExtension`: **the reversed direction**. |
| A6 finite-level / pro-étale tower | `Conditional/FiniteLevelIntegralModels.lean` (`FiniteLevelQuotient`, `FiniteLevelSystem`, `IsSmoothLevelTower`), `ProEtale.IsVasiuProEtaleCover`, `Conditional/FullAmbientModelPair.lean`, previous round's `Concrete/LevelModuliTower.lean`, `Conditional/CofinalLevelLimit.lean` | The tower machinery is complete and is **not** needed to construct a full object: it is needed only to state and prove structure *on* one. | **Interface defect confirmed**: `FullPrimeToPICM` makes `levels`, `isLimitOfLevels` and `levelwiseExtension` *constructor inputs*, so no full object can be exhibited before its entire compact-open tower and its level-wise extension clause are supplied. |

### A5 classification of the uses of `levelwiseExtension`

All 18 textual occurrences reduce to four declarations:

| use | classification |
|---|---|
| field of `FullHeckeICM.FullPrimeToPICM` (`Conditional/FullPrimeToPHeckeICM.lean`) | **interface-only**. It exists to feed `ProEtaleEP.hasExtensionProperty_of_levelwise`. In the source the EP of the full object is proved first. |
| field of `StandardModularHeckePrimeToPModel.ModularPrimeToPICM` | interface-only, inherited from the above |
| field of `StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource` and of `StandardModularActualPrimeToPTower.ActualModularPrimeToPTowerSource` | interface-only, inherited; these are the K-CERT residual clauses |
| the audit remarks in `StandardModularVa3PrimeToPLevelAudit` / `…Production` | documentation |

No use is *genuinely required by the source*: Vasiu never states a level-wise
extension clause. It is a sufficient condition introduced by the current
carrier.

---

## Part B — minimal new full-object carrier

**No new carrier was introduced.** The census shows that a
`FullHodgeNormalizationModel` structure would today consist of fields that are
either (i) already definitions of `SchemeNormalizationData` (the model, the
normalization morphism, the generic map) or (ii) hypotheses that no existing
object can discharge because the ambient prime-to-`p` Siegel model of A1 does
not exist. Introducing the wrapper now would be rebundling, which the roadmap
explicitly forbids. Instead the round contributes the two *theorems* that such a
carrier would have to justify (Part D), stated directly about
`SchemeNormalizationData`.

---

## Part C — construction of the full Hodge model by normalization

**Blocked, with a precise blocker.** The construction

```
actualHodgeFullModel := normalization of (ambient prime-to-`p` Siegel model)
                        in (actual prime-to-`p` Hodge generic object)
```

cannot be written today, because **neither** of its two inputs exists at the
prime-to-`p` index:

* the ambient side (A1): only the level-three integral modular model exists;
  there is no prime-to-`p` Siegel/Mumford moduli scheme and no theorem producing
  one;
* the generic side (A2): the exact generic package is indexed by a finite adelic
  level; the prime-to-`p` generic Shimura object is not available as a scheme.

Everything downstream of those two inputs *is* available: given them,
`SchemeNormalizationData` makes the model a definition, `nu` is integral by
construction, `IsNormalizationOfIn` is a theorem, uniqueness of normalizations
is a theorem, compatibility with the cover→ambient morphism is
`CoverModelPresentation.factorization` / `coverGenericIso_factorization`, and the
prime-to-`p` action extends functorially by
`ICMGeometry.extendGenericActionOfHealthyRegular` (see Part D/F).

So the exact missing construction theorem is **one** statement:

> **(C-gap) prime-to-`p` ambient moduli object.** There is a faithfully flat
> `O_(v)`-scheme `𝒜^p` with a prime-to-`p` Hecke action whose generic fibre is
> the prime-to-`p` Siegel (here: modular) moduli object, together with a qcqs
> morphism from the actual Hodge-type prime-to-`p` generic object into it.

This is exactly the object the previous rounds tried to manufacture as an
inverse limit of finite levels; in the source it is the Mumford moduli scheme
with its prime-to-`p` level structures, and it is *not* obtained as a limit of
an already-constructed tower.

Evidence for the blocker: the complete list of declarations in the repository
whose type is `IntegralModelScheme _` consists of
`CorrectedPreabelianTransferSourceData.affine` and `…emptyModel` (trivial),
`StandardModularIntegralLevelThreeProduction.modularIntegralLevelThreeModel`,
`StandardModularLevelThreeComponentTower.componentModel`,
`StandardModularCoverNormalization.coverNormalizationModel` and
`StandardModularNonconstantTower.coverModel` — every non-trivial one is at a
*fixed finite level*. No prime-to-`p` ambient model is constructed anywhere.

---

## Part D — extension property directly from the full object

Contributed this round (machine-checked, no `sorry`, no new axiom):

`RequestProject/Conditional/NormalizationFirstExtensionProperty.lean`

* `NormalizationFirstEP.NormalizationLiftsHealthyRegular` — the single classical
  clause of the normalization-first route ([Va3, 3.4.1]; Stacks 035Q): for a
  healthy regular test scheme `Y`, an `O`-morphism `v : Y ⟶ 𝓜` into the ambient
  model and a lift `u : Y_K ⟶ 𝓝_K` of its generic fibre, there is a *unique*
  `O`-morphism `Y ⟶ 𝓝` over `𝓜` with generic fibre `u`. It mentions no level,
  no compact open subgroup and no limit.
* `NormalizationFirstEP.hasExtensionProperty_normalization` — **the target
  theorem**: `HasExtensionProperty T (ambient)` together with that lifting clause
  gives `HasExtensionProperty T (normalization)`. Both halves (existence and
  uniqueness) are reduced to the ambient model, exactly as in the source.
* `NormalizationFirstEP.heckeActionOfNormalization` — the **full prime-to-`p`
  action is constructed, not assumed**: from the extension property just proved,
  healthy regularity of the normalization and a Hecke action on its generic
  fibre, `ICMGeometry.extendGenericActionOfHealthyRegular` produces the action
  on the integral model, with no tower and no smoothness hypothesis.
* `NormalizationFirstEP.exists_levelwise_extension_of_hasExtensionProperty` —
  the **dependency inversion, machine-checked**: for an arbitrary finite-level
  system, the *existence* half of the level-wise extension clause is a theorem
  of the EP of the full object. Hence `levelwiseExtension` is not an independent
  source input once the full object is constructed first.

So the EP of a Hodge-type normalization is now reduced to exactly one classical
source theorem (the normal-lifting clause), plus the EP of the ambient moduli
model — which for the Siegel/Mumford object is the good-reduction statement for
abelian schemes over healthy regular bases, i.e. the Néron–Ogg–Šafarevič /
Faltings input the source itself uses. Nothing in that route passes through
`∀ H, finite-level map extends`.

---

## Part E — finite-level tower after the full model

Not attempted this round: it is gated on Part C, whose blocker is explicit
above. The supporting infrastructure is in place and unchanged
(`FiniteLevelSystem`, `IsSmoothLevelTower`, `ProEtale.IsVasiuProEtaleCover`,
`FullAmbientPair.proEtaleCoverOfSmoothQuasiCompact`, the previous round's
`LevelModuliTower` and `CofinalLevelLimit`), together with the congruence
neighbourhood-basis material added this round (below), which is what a cofinal
principal subsystem argument needs.

---

## Part F — dependency comparison with `FullPrimeToPICM`

### old direction (current interface)

```
levels : FiniteLevelSystem  +  isLimitOfLevels  +  levelwiseExtension
        → model_extensionProperty (full EP)
        → full carrier
```

### normalization-first direction

```
ambient Siegel model (+ its EP)  +  actual Hodge generic object  +  normalization
        → full EP        (hasExtensionProperty_normalization)
        → full action    (extendGenericActionOfHealthyRegular)
        → finite quotients, pro-étale tower, level-wise extension (existence half)
```

Field-by-field verdict for `FullHeckeICM.FullPrimeToPICM`:

| field | status in the normalization-first direction |
|---|---|
| `model`, `modelStructure` | **definition** (`SchemeNormalizationData.normalization`, `.structureMorphism`) once the C-gap object exists |
| `model_surjective` | theorem, via the ambient model and integrality of `ν` (already available in the finite-level analogue: `ActualModularPrimeToPTowerSource.model_surjective`) |
| `model_flat` | theorem in the same way (`ActualModularPrimeToPTowerSource.model_flat`) |
| `action` | **constructed**: `NormalizationFirstEP.heckeActionOfNormalization`, i.e. `ICMGeometry.extendGenericActionOfHealthyRegular` applied to the EP just proved — no smoothness, no tower |
| `levels` | still data, but *downstream* data (a choice of quotients); the quotient machinery is independent of the construction of the model |
| `isSmoothTower`, `isProEtaleAtBaseLevel` | genuine source statements, proved *after* the model (Part E) |
| `isLimitOfLevels` | **not needed to construct the model**; in the source it is a property of the constructed object |
| `levelwiseExtension` | **existence half is a theorem** (`exists_levelwise_extension_of_hasExtensionProperty`); only the uniqueness half (schematic density of the generic fibre in a finite level) is extra, and it is not a source clause |

This is the machine-checked part of the "minimum acceptable success" criterion:
the current carrier makes the *consequences* of the full object into its
*constructor inputs*.

---

## Also landed this round (supporting infrastructure, Part E)

Independent, additive modules, all `sorry`-free:

* `RequestProject/Vasiu/StandardModularAwayFromPNeighbourhoodBasis.lean` — the
  congruence neighbourhood basis of `0` in `𝔸_f^p`:
  `exists_integralMultiple_subset_of_mem_nhds_zero` (every neighbourhood of `0`
  contains `N · Ẑ^p` for some `N ≠ 0` prime to `p`), proved by compactness and
  the finite intersection property from
  `awayFromPIntegralMultiple_iInter_eq_zero` (`⋂_N N · Ẑ^p = {0}`), which in turn
  uses a general valuation lemma `eq_zero_of_valuation_le_pow` and the fact that
  every away-from-`p` place of `ℚ` is cut out by a prime `q ≠ p`.
* `RequestProject/Concrete/AffineGroupPointsGeneratedTopology.lean` — if the
  coordinate algebra of an affine group is generated by a family of coordinates,
  its point topology is induced by that family
  (`evaluationTopology_eq_induced_of_adjoin_eq_top`), via the subalgebra of
  coordinates with continuous evaluation.
* `RequestProject/Concrete/GeneralLinearCoordinateAntipodeGenerators.lean` —
  `k[GL_n]` is generated by the matrix entries together with their antipodes
  (`adjoin_range_entryAntipodeFamily_eq_top`), the algebraic input which makes
  the previous item applicable to `GL_n` and to its closed subgroups.

These are the pieces a cofinal principal-level argument needs; they are stated
for general affine groups and general `GL_n`, not for one carrier.

---

## Exit criterion

Reached: **minimum acceptable success, plus the Part D reduction.**

* the dependency reversal of the current carrier is identified and, for the
  level-wise clause, machine-checked;
* the normalization-first extension property is proved, reducing the EP of a
  Hodge-type normalization to one classical source theorem plus the EP of the
  ambient moduli model;
* the single blocker for the actual construction (Part C) is isolated as the
  missing prime-to-`p` ambient moduli object.

K-CERT is **not** complete, and nothing in this round claims otherwise.
