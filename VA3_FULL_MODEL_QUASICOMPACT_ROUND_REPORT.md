# Round report — the production base returns to the full prime-to-`p` model, and its quasi-compactness is a theorem

Date: 2026-09-19 (second round of the day).  Toolchain: Lean v4.28.0 /
Mathlib v4.28.0 (pinned).  The whole library builds; the new modules are free of
`sorry`, `admit`, custom axioms and unsafe declarations, and every new endpoint
verifies with `propext`, `Classical.choice`, `Quot.sound` only.

New modules:

* `RequestProject/Conditional/FullPrimeToPQuasiCompact.lean`
* `RequestProject/Vasiu/StandardModularVa3PrimeToPFullProduction.lean`

Extended module:

* `RequestProject/Vasiu/StandardModularVa3PrimeToPLevelAudit.lean`

## 0. Where the live frontier is

The corrected Va3 6.2.3 path is closed and was not touched: the corrected
compact open subgroup `H₀⁺ = ⟨K(3), δ⟩`, the seventeen source fields, the deck
quotient and deck torsor, nontriviality of the transfer, `hproj`, the adelic
topological-group results, `hbaseLevelCorrectedDerived`, `hequivCorrectedDerived`
and the corrected honest-M1 machinery all stand as they were.

The live frontier is the **production carrier**: which object plays Va3's
ambient integral canonical model `𝓜`, and which clauses about it the production
still consumes.

## 1. The central new theorem: quasi-compactness of the full model

`FullHeckeICM.FullPrimeToPICM.quasiCompact_model` (and its space-level form
`compactSpace_model`):

> For the source-facing full prime-to-`p` object of [Va3, 3.2.3 1), 2)], the
> structure morphism `𝓜 ⟶ Spec O` is quasi-compact.

The proof uses only clauses the carrier already has, and uses the **full**
object, not a finite-level substitute:

* `BelowBaseLevel` — the compact open levels `H^p ⊆ H₀` form a cofiltered index:
  `H₀` is one, and `CompactOpenSubgroup.inf` (an open subgroup of a topological
  group is closed, so the intersection of two compact open subgroups is compact
  open) provides lower bounds;
* `levelDiagram`, `levelCone` — the actual diagram of quotients `𝓜/H^p` with
  the natural transitions, and the cone whose components are the actual
  projections;
* `isLimitLevelCone` — that cone is a limit cone.  This is the carrier's clause
  `isLimitOfLevels` (a universal property over *all* compact open levels)
  restricted to the subsystem below `H₀`; cofinality is `H^p ∩ H₀ ⊆ H^p`, and
  the restriction argument is written out without any new assumption;
* the transitions below `H₀` are **finite** (`IsSmoothLevelTower.finite`), hence
  affine morphisms, and each level is of finite type over `Spec O`
  (`IsSmoothLevelTower.quasiCompact`), hence a compact space;
* `AlgebraicGeometry.Scheme.compactSpace_of_isLimit` (EGA IV 8; stacks 01Z2) then
  gives `CompactSpace 𝓜`, and `quasiCompact_of_compactSpace` gives
  quasi-compactness of `𝓜 ⟶ Spec O`, the base being affine hence
  quasi-separated.

The one general inverse-limit theorem this needs was already in pinned Mathlib,
so nothing had to be isolated as a conditional statement.

At the modular index this specializes to
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM.quasiCompact_model`.

## 2. The production base is restored to the full model

`StandardModularVa3PrimeToPFullProduction`:

* `ofPrimeToPFull` — the modular production datum whose base integral model is
  Va3's own `𝓜` and whose compact-open tower is the carrier's own tower
  `ModularPrimeToPICM.baseTower` of levels below `H₀`;
* `va3WiringInputsFull` — Va3 6.2.3's single wiring input `hqcBase` is supplied
  by `quasiCompact_model`: **no finite level replaces `𝓜`, and no caller
  supplies quasi-compactness**;
* `baseTower_isNonconstant_full` — nonconstancy of the tower is the carrier's
  own anti-vacuity theorem (`transition_fineLevel_not_isIso`);
* `honestM1WitnessCorrectedFull`, `targetMConclusion_ofPrimeToPFull` — the
  honest M1 witness and the public Target-M endpoint over the full-model
  production.

## 3. Did the finite-level shortcut survive the hostile audit?

**No, not as a source-faithful final production.**  It survives only as a
*conditional* route, and the round strengthens the case against it:

1. `not_isIntegralCanonicalModel_productionBaseModel_of_fineLevel_eq_levelThree`
   (already present, rebuilt this round): if the production level were the
   level-three level, the retained clause `baseModel_isICM` would be
   unsatisfiable.
2. The carrier does have `fineLevel < levelThree` **strictly**
   (`ModularPrimeToPICM.fineLevel_lt_levelThree`, from the anti-vacuity witness),
   so the refutation of 1 does not apply to it directly.
3. New: `not_icm_at_two_comparable_levels` — two comparable finite levels of the
   carrier are **never** both integral canonical models of the same generic
   object compatibly with the transition between them.  Its general form is
   `isIso_of_icm_comparison`: a morphism between two integral canonical models
   realizing the comparison of their generic-fibre identifications is an
   isomorphism ([Va3, 3.2.4]), which contradicts
   `transition_fineLevel_not_isIso`.
4. Consequently no theorem of the carrier establishes the extension property —
   hence the integral-canonical-model clause — at *any* finite level; the
   carrier's own extension clause `levelwiseExtension` is deliberately
   restricted to `K`-morphisms coming from the full object.  "Strictly finer
   than level three" does *not* imply ICM, and nothing here assumes it does.

The finite-level route is therefore classified **conditional**, and the
quasi-compactness argument that motivated it is no longer needed: that clause is
now a theorem for the full model.

## 4. Exact status of the full-model route, and the precise remaining frontier

`baseModel_isICM_full_of_smooth_of_genericIso` reduces the full-model
production's remaining clause to exactly two ingredients:

* **the generic-fibre identification** `𝓜_K ≅ Sh` with the exact adjoint generic
  object of the production index, over `Spec K` — this is the source's own
  clause [Va3, 3.2.3 1)];
* **Mathlib smoothness** `Smooth (𝓜 ⟶ Spec O_(v))`.

Everything else is a theorem: surjectivity (`model_surjective`), the extension
property (`model_extensionProperty`, from `isLimitOfLevels` and
`levelwiseExtension`) and quasi-compactness (`quasiCompact_model`).

The second ingredient is **not** merely unsupplied: it is refutable.  The new
module `RequestProject/Conditional/FullPrimeToPFinitePresentation.lean` proves,
for any `FullPrimeToPICM` over a noetherian base:

* `exists_level_retraction_of_lfp` — if `𝓜 ⟶ Spec O` is locally of finite
  presentation, the identity of `𝓜` factors through a single finite level:
  there are `H^p ⊆ H₀` and `g : 𝓜/H^p ⟶ 𝓜` over `Spec O` with `proj ≫ g = 𝟙`
  (Mathlib's descent of finitely presented morphisms along cofiltered limits
  with affine transitions, applied to the limit presentation of §1);
* `exists_level_action_trivial_of_lfp` — hence the whole compact open subgroup
  `H^p` acts **trivially** on `𝓜`: every `h ∈ H^p` fixes the projection, and
  composing with the retraction turns that invariance into
  `(action h).toHom = 𝟙`;
* `not_locallyOfFinitePresentation_model`, `not_smooth_model`,
  `not_isIntegralCanonicalModel_model` — therefore, as soon as the prime-to-`p`
  action is **non-discrete** (no compact open level acts trivially on `𝓜`), the
  full model is not locally of finite presentation, not Mathlib-smooth, and not
  an integral canonical model in the sense of
  `ICMGeometry.IsIntegralCanonicalModel`.  At the modular index this is
  `not_baseModel_isICM_full_of_action_nondiscrete`.

So the frontier is now sharp, and it is a **design** statement rather than a
missing geometric input:

> `ActualModularProductionInput.baseModel_isICM` is stated with the finite-level
> predicate `ICMGeometry.IsIntegralCanonicalModel`, whose `smooth` field is
> Mathlib's `Smooth`.  At a finite level that predicate contains an extension
> property which is refuted at level three and which no carrier clause supplies
> at a finer level; at the full model its smoothness field is refuted by
> non-discreteness of the Hecke action.  The repair is therefore to restate the
> production's base-model clause with the source's own predicate
> `FullHeckeICM.FullPrimeToPICM`, in which smoothness of finite type lives on
> the quotients `𝓜/H^p` and the extension property is a theorem for `𝓜`.

That restatement changes the signature of `ActualModularProductionInput`, hence
touches the closed Va3 6.2.3 consumers, and was deliberately not carried out in
this round.  The only carrier clause it additionally needs is the
non-discreteness itself, in the form

```text
action_nondiscrete : ∀ H : CompactOpenSubgroup Γ, H.toSubgroup ≤ baseLevel.toSubgroup →
  ∃ h ∈ H.toSubgroup, (action h).toHom ≠ 𝟙 model
```

which strengthens the carrier's present single anti-vacuity witness (`witness`,
`witness_moves`, giving one non-isomorphic transition
`𝓜/H^p_fine ⟶ 𝓜/H^p(3)`) to a statement about **every** compact open level.

## 5. Remaining caller assumptions of the full-model production

`ofPrimeToPFull X baseModel_isICM coverPresentation toBase_etale toBase_surjective
coverModel_isICM coverModel_connected` consumes, besides the carrier `X`:

* `baseModel_isICM` — [Va3, 3.2.3] for `𝓜` at the exact adjoint generic object,
  reduced by `baseModel_isICM_full_of_smooth_of_genericIso` to the generic
  identification plus Mathlib smoothness, the latter refutable under
  non-discreteness of the Hecke action (section 4);
* `coverPresentation`, `toBase_etale`, `toBase_surjective`, `coverModel_isICM`,
  `coverModel_connected` — [Va3, 6.1.2] for the Hodge cover `𝓜₁ ⟶ 𝓜` and
  [Va3, 3.2.3] for `𝓜₁`.

Nothing else: Va3 6.2.3's seventeen source fields, the nontriviality of the
transfer, its quasi-compactness clause and the nonconstancy of the base tower
are all internal.

## 6. Is `targetMConclusion_ofPrimeToP` non-vacuous / source-faithful?

`targetMConclusion_ofPrimeToP` (finite-level base) and
`targetMConclusion_ofPrimeToPFull` (full-model base) are both **conditional**:
each is a theorem about an arbitrary carrier `X` together with the clauses
listed above, and no `ModularPrimeToPICM` has been constructed.  They are not
vacuous in the technical sense — every anti-vacuity clause of
`HonestM1Witness`, including nonconstancy of the tower and nontriviality of the
transfer, is discharged internally — but their satisfiability rests on the
unconstructed carrier and on the clauses of §5.  The full-model endpoint is the
source-faithful one as regards the *ambient object* (`𝓜`, not a finite level)
and as regards the extension property; its residual non-faithfulness is exactly
the Mathlib smoothness of section 4, which section 4 shows to be refutable for
a non-discrete Hecke action.  Neither endpoint may be called closed, and this
report does not call them closed.

## 7. Fixed four-milestone status (unchanged taxonomy)

| target | state | note after this round |
| --- | --- | --- |
| **K-IMP** | complete | unchanged |
| **K-CERT** | open | the clauses of §5 remain to be constructed on actual source objects |
| **M0-T** | open | unchanged |
| **M1** | open | the ambient-model quasi-compactness clause of the modular invocation is now a theorem; the carrier itself is still unconstructed |
