> **Superseded semantic report.** The definition described below is only flat
> weighted-root generation and is classified `B_DEFECT` by Revision 5. It is
> not source-faithful reductivity.

# P2A part 2 — `IsReductive` is now a definition

Round R2, Prompt 1.  Module added: `RequestProject/Concrete/ReductiveGroupScheme.lean`
(sorry-free).  Companion decision record:
`docs/reports/ARCHITECTURE_INVERSION_ISREDUCTIVE_SELECTION.md`.

## 1. What was defined

| declaration | content |
| --- | --- |
| `VasiuICM.splitTorus k r` | the actual `r`-fold product of `AffineGroupHopf.multiplicativeGroup k`, built with `AffineGroupProduct.prod` |
| `splitTorus_zero`, `splitTorus_zero_Coord`, `splitTorus_succ_Coord` | `splitTorus k 0` is the trivial group; the coordinate ring recursion |
| `splitTorusOneEquiv` | `O(splitTorus k 1) ≃ₐc[k] LaurentPolynomial k` (bialgebra equivalence) |
| `torusCharacter`, `splitTorusFirstProj` | the characters of the split torus, and the first projection, with surjectivity |
| `AffineGroupHopf.torusConjugationMap`, `AffineGroupHopf.rootWeightMap` | the two coordinate maps whose equality expresses "the torus acts on `U_α` through `α`", each with a naturality lemma |
| `AffineGroupHopf.SplitReductiveDatum G` | rank, split maximal torus with surjective coordinate map, finite symmetric set of nonzero roots, root subgroups `𝔾ₐ ↪ G`, the weight condition, and the generation clause |
| `AffineGroupHopf.SplitReductiveDatum.transport` | transport of a datum along a bialgebra isomorphism of coordinate algebras |
| `AffineGroupHopf.IsSplitReductive` | `Nonempty (SplitReductiveDatum G)` |
| `AffineGroupHopf.IsReductive` | **defined** as `IsSplitReductive`; the docstring says so |
| `AffineGroupHopf.IsReductive.transport` | stability under isomorphism |

`IsReductive` is therefore a *definition* on actual represented affine groups,
not a caller-selected predicate.

### The one deliberate weakening

SGA 3's generation condition is schematic density of the big cell
`U⁻ · T · U⁺`.  Openness of a subscheme is not expressible for this carrier, so
the datum instead carries the closed-subgroup form: *every closed subgroup
scheme of `G` through which the torus and all root subgroups factor is `G`
itself*.  This is weaker than SGA 3's clause, hence `SplitReductiveDatum` is
easier to inhabit and any statement *assuming* reductivity is correspondingly
weaker.  No endpoint currently assumes it (§4 below), so the weakening is inert
today; it is recorded here and in the selection document so that it cannot
become invisible.

## 2. Witnesses

Delivered, proved, sorry-free:

* **Positive.** `splitTorus_isReductive : ∀ k r, (splitTorus k r).IsReductive`
  (identity torus embedding, empty root set), and its two specializations
  `multiplicativeGroup_isReductive` (`𝔾ₘ`) and `trivial_isReductive`
  (the trivial group, `r = 0`).
* **Negative.** `not_isReductive_additiveGroup :`
  `∀ k [CommRing k] [Nontrivial k], ¬ (AdditiveGroupCoordinate.affineGroup k).IsReductive`.
  Argument: if `𝔾ₐ` carried a datum of rank `0` there are no nonzero characters,
  hence no roots, and the generation clause applied to the augmentation subgroup
  forces the ideal `(X)` of `k[X]` to be `⊥`, false over a nontrivial ring; if
  the rank is `r + 1`, composing the torus embedding with `splitTorusFirstProj`
  produces a surjective bialgebra map `k[X] ↠ LaurentPolynomial k`, under which
  the primitive `X` must go to a primitive element of a group algebra, hence to
  `0` (`VasiuICM.MonoidAlgebraPrimitive.primitive_eq_zero`), so the image is the
  constants — contradicting surjectivity onto `T 1`.
* **Stability.** `IsReductive.transport` along a bialgebra isomorphism of
  coordinate algebras (this covers `Concrete/AffineGroupTransport`).

**Not delivered, opened instead** (`RequestProject/Open/FppfLocallySplitReductive.lean`):

* `OpenSplitReductive.generalLinear_isSplitReductive` — `GL_n` is split
  reductive.  The torus, the roots `e_i − e_j` and the elementary root subgroups
  of `Concrete/GeneralLinearRootSubgroup.lean` are all available; the generation
  clause is schematic density of the big cell, i.e. the Gauss/LU decomposition
  of the generic matrix over the localization at the leading principal minors
  for an unordered `Fintype n`.  The material in
  `Conditional/AE3H0PrimeRootBigCellSmoothness.lean` and
  `Conditional/SGA3RepresentedBigCell.lean` does not discharge it.  The prompt's
  acceptance criterion asked for this witness; it is **not** met, and the
  statement is recorded as an open target rather than assumed anywhere.
* `OpenSplitReductive.isReductive_baseChange` — ascent along an arbitrary base
  change.  The torus, roots and root subgroups base change; the *generation*
  clause quantifies over all closed subgroup schemes of `G_S` and its ascent
  needs flat-base-change lemmas for Hopf ideals that this tree does not have.
  Stability under `Concrete/AffineGroupBaseChange` is therefore **open**;
  stability under isomorphism/transport is proved.
* `OpenSplitReductive.fppfLocallySplit_isReductive` — the SGA 3 Exp. XXIV §4
  generalization to groups that are only fppf-locally split.

## 3. Regression fixture

`RequestProject/Audit/IsReductiveInversionGate.lean` (new) contains checked
`#guard_msgs` fixtures for: the signature of the actual definition
`AffineGroupHopf.IsReductive`; the two positive witnesses; the negative witness;
and the *still-present* boundary field
`RepresentedGroupBoundary.IsReductive`, so that its removal cannot happen
silently and must be accompanied by consumer migration.

The prompt asked for a fixture recording that
`RepresentedGroupBoundary.IsReductive` is an **unknown constant**, i.e. for the
field to be retired in this round.  It is not retired; §4 explains why, and the
fixture records the true current state instead of a false one.

## 4. The seventeen consumers

The predicate is consumed at exactly seventeen sites.  Classification against
the new definition (`unchanged` = the site's meaning and provability are
untouched by the definition landing; `strengthened` = the site would state
strictly more if migrated; `newly requiring a hypothesis` = migration makes the
site unfillable without new input).

| # | site | role | classification if migrated to `AffineGroupHopf.IsReductive` |
| --- | --- | --- | --- |
| 1 | `Conditional/CorrectedHodgeCoverSourceData.lean:202` `IntegralModelAtP.modelReductive` | hypothesis field | **strengthened** — becomes an actual condition on the actual `ℤ_(p)`-model |
| 2 | `…:314` `adjointReductive` | hypothesis field | **strengthened** — actual condition on the actual `ℚ`-group |
| 3 | `…:745` `rationalBoundary.IsReductive := fun _ => True` | interpretation in the trivial model | **newly requiring a hypothesis** — the field disappears; wherever the model must *supply* reductivity it must exhibit a datum |
| 4 | `…:749` `integralBoundary.IsReductive := fun _ => True` | interpretation | as #3 |
| 5–6 | `Conditional/DerivedCentreReductivity.lean:207,209` `StandardTheorems.quotientReductive` (hypotheses `Γ.IsReductive T`, `Γ.IsReductive D`; conclusion `Γ.IsReductive Q`) | external SGA 3 theorem | **newly requiring a hypothesis** — see §5 |
| 7–8 | `…:220` `StandardTheorems.isReductive_of_isIsomorphism` | external theorem | **unchanged in force, provable after migration** — it is exactly `IsReductive.transport`, now a theorem |
| 9 | `…:251` `Lemma316Data.derivedReductive` | hypothesis field | **strengthened** |
| 10 | `…:253` `Lemma316Data.centreReductive` | hypothesis field | **strengthened** |
| 11 | `…:384` conclusion of `vasiu_lemma_3_1_6` | endpoint | **strengthened** — the endpoint would assert actual reductivity of the actual closure |
| 12 | `…:385` `hQ` inside that proof | proof step | **unchanged** — it is the application of #5–6 |
| 13 | `…:515` `RepresentedModel.geometry.IsReductive := fun _ => True` | interpretation | **newly requiring a hypothesis** — the model must then prove reductivity of its actual carriers |
| 14 | `…:560` `RepresentedModel.endpoint` | model endpoint | **newly requiring a hypothesis**, via #13 and #5–6 |
| 15 | `Audit/TrivialMoonenModel.lean:606` `trivialModel_derivedCentre_endpoint` | trivial-model certificate | **newly requiring a hypothesis**, via #14 |
| 16 | `Audit/TrivialMoonenModel.lean:619` `trivialModel_derivedCentre_reduces : … ↔ True` | trivial-model certificate | **would become false** — see §5 |
| 17 | `Concrete/AffineGroupMorphismProperties.lean:366` | the field declaration itself | the site to be retired |

Consumer count is unchanged at seventeen: this round adds **no** new consumer of
the boundary field, in conformity with the standing rule.  The new module and
the new audit gate speak about `AffineGroupHopf.IsReductive`, not about the
field.

## 5. Why the field was not retired in this round

Retiring the field forces the represented model in
`Conditional/DerivedCentreReductivity.lean` to interpret reductivity by the
actual definition.  Two obligations then become unfillable with what the tree
contains:

1. `StandardTheorems.quotientReductive` is currently
   `fun _ _ _ _ _ _ _ _ _ => trivial`.  Against the actual definition it is the
   SGA 3 statement "if `T` and `D` are reductive, `N ≤ T × D` is central, finite
   and flat, and `π : T × D → Q` is a central fppf quotient by `N`, then `Q` is
   reductive" — universally quantified over `T`, `D`, `Q`, so it cannot be
   discharged by exhibiting a datum for one particular `Q`.  Proving it needs
   descent of a split reductive datum along a central fppf isogeny, which this
   development does not have (and which is exactly the open base-change item of
   §2).  The usual escape — a zero base ring — is closed, because
   `DerivedCentreBase` requires `IsDomain R`.
2. `Audit/TrivialMoonenModel.lean:619`,
   `trivialModel_derivedCentre_reduces : … ↔ True`, is proved by `Iff.rfl` and
   holds *because* reductivity is interpreted as `True`.  With the actual
   definition it is no longer `rfl`, and it is not obviously true; it is a
   trivial-model certificate and, per the governance rule, must be **fixed in
   the same commit as any change that stales it, never deleted**.

Both obligations belong to the migration prompt (P2A part 3), which is a
separate run.  This round therefore lands the definition, the witnesses, the
open items and the regression fixture, and leaves the field in place with its
retirement guarded.

## 6. Verification

* `lake build RequestProject.Concrete.ReductiveGroupScheme` — clean.
* `lake build RequestProject.Audit.IsReductiveInversionGate` — clean, all
  `#guard_msgs` matching.
* `lake build RequestProject.Open.FppfLocallySplitReductive` — clean.
* Full `lake build`, `./scripts/run_semantic_gates.sh`, and the panic scan over
  `AUDIT/build.log` — see the commit's `AUDIT/` artefacts.
* No `sorry`, `axiom`, `admit`, `native_decide` or `implemented_by` in any file
  added by this round.
