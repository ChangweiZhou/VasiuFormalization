# Vasiu Formalization: Second Hostile Source-Fidelity Audit

Date: 2026-09-20 (second pass, same day)
Repository checkpoint: `b8ef6aa` (`archon-pilot`), working tree clean apart from
the first-pass audit document.
Predecessor: `VASIU_UNITED_HOSTILE_AUDIT_2026-09-20.md` (findings F01–F17).

## 1. Purpose, Evidence and What Was Actually Verified

This pass was commissioned after a completion claim was made and independently
contradicted. It is deliberately adversarial: the working assumption is that
every reassuring label is wrong until its Lean signature says otherwise.

Unlike the first pass, this audit **did** run machine checks. What was verified:

| Check | Method | Result |
|---|---|---|
| Literal `sorry` | regex over 1071 `.lean` files, excluding prose | **0** |
| Declared `axiom` | regex | **0** |
| `native_decide` / `unsafe` / `@[implemented_by]` | regex | **0** |
| Module count | filesystem | **1071** `.lean` files |
| Import closures | transitive closure script | see F-N05 |
| Whole-project build | `lake build` | launched; result appended in §10 |

What was **not** done: a theorem-by-theorem re-derivation, an axiom trace of
every headline declaration, or a proof that any carrier is empty.

**The central methodological point of this pass:** the repository is
logically clean. There is no `sorry`, no custom axiom, no kernel bypass. Every
defect below is therefore a *semantic* defect — a true theorem about the wrong
object, or a true theorem whose name claims more than its statement. A green
build is not evidence against any finding in this document, and the absence of
`sorry` is not evidence for any completion claim.

## 2. Executive Verdict

**The repository does not currently contain a formalization of Vasiu's theorem.
It contains several disconnected formalization-shaped subgraphs, at least two of
which state the source's headline theorems as content-free lemmas over arbitrary
categories, and label them "status: proved".**

The first pass documented drift inside the modular production chain. This pass
found that the problem is one level up: **there is no single object, no single
definition, and no single endpoint.**

- Four mutually incompatible definitions of "integral canonical model" coexist.
- The module named `Main.lean`, which `docs/PROJECT_LAYOUT.md` calls "the
  capstone", proves Vasiu's Theorems over **arbitrary categories with arbitrary
  predicates**, and reaches **zero** modules of the actual modular production.
- The production chain and the capstone share **2** modules out of 165 and 466.
- **442 of 1071 modules (41%)** lie in no capstone's import closure at all.

Separately, on the source side, two facts material to any completion claim were
confirmed from Vasiu's own later papers held in this repository:

1. Vasiu's Theorem 2 — the project's target — is **starred** in the source: not
   fully proved there for preabelian types that are not of abelian type.
2. The exact section the formalization cites 13 times for its single
   healthy-regular constraint is the section Vasiu **later corrected**.

## 3. Findings Register (new)

Prior findings F01–F17 were spot-checked and none was observed to be repaired.
New findings are numbered N.

| ID | Severity | Finding |
|---|---|---|
| N01 | Critical | `Main.lean` states Theorems 1 and 2 over arbitrary categories and labels them "status: proved"; `hodge_main`'s proof is a tautology and EP is a hypothesis |
| N02 | Critical | `Framework.IsICM` is a three-clause fragment over arbitrary categories; the tower and Hecke clauses are dropped "into the docstrings" |
| N03 | Critical | `gst_corollary_8_2_3` and neighbours are pure propositional logic over bare `Prop` variables, under GST theorem numbers |
| N04 | Critical | No single definition of the target object: ≥4 ICM notions, ≥3 EP notions, not interchangeable |
| N05 | Critical | No single endpoint: 175 root modules, capstones essentially disjoint, 41% of modules orphaned |
| N06 | Critical | **Source**: the formalization is sourced against the paper in which Theorem 2 is starred, not against the later Vasiu papers that complete it; no statement carries the residual restriction |
| N07 | Critical | **Source**: the cited proof of `healthy_of_smooth` is the one Vasiu later corrected; the correction is in this repository and is never cited |
| N08 | High | Citation-key collision: three incompatible `[Va*]` numbering systems, one of them load-bearing |
| N09 | High | `Va3Lemma623TransferTheorem` does not state Va3 Lemma 6.2.3 |
| N10 | High | Non-vacuity theater: the witness for `FullPrimeToPICM` is the identity on the base with the trivial group |
| N11 | High | `ofPrimeToPFull` assumes ICM for both models in order to build the datum whose theorem concludes ICM |
| N12 | Medium | `healthy_of_smooth` is stated for an arbitrary `CommRing`; Faltings' ramification hypothesis lives only in prose |
| N13 | Medium | `CURRENT_FRONTIER.md` contains 17 separate "# Current Frontier" sections |
| N14 | Medium | `docs/PROJECT_LAYOUT.md` states 569 modules and names a capstone that reaches none of the production |

## 4. The Capstone Is Not About Schemes

### N01. `Main.lean` proves the source's theorems over arbitrary categories

`RequestProject/Framework.lean:37` and `RequestProject/Main.lean:159`:

```lean
variable {Sch : Type u} [Category Sch] {Gen : Type v} [Category Gen]
```

`Sch` is **not** `AlgebraicGeometry.Scheme`. It is an arbitrary category. `Gen`
is another. `Healthy`, `Smooth`, `FormallySmooth` are arbitrary predicates
`Sch → Prop`, and `genFib` is an arbitrary functor.

In that setting `RequestProject/Main.lean:184` states:

```lean
/-- **Theorem (Hodge type; status: proved) — Theorem `thm:hodge-main`, §1.2.** -/
theorem hodge_main (genFib : Sch ⥤ Gen) (Healthy Smooth FormallySmooth : Sch → Prop)
    {Sh : Gen} {N : Sch} {Admissible : Prop}
    (hadm : Admissible)
    (hchain : FormalSmoothnessFromAdmissible Admissible FormallySmooth N)
    (fs_smooth : FormallySmooth N → Smooth N)
    (hep : HasEP genFib Healthy N)
    (hi : genFib.obj N ≅ Sh) :
    IsICM genFib Healthy Smooth Sh N :=
  ⟨fs_smooth (hchain hadm), hep, ⟨hi⟩⟩
```

and `FormalSmoothnessFromAdmissible Admissible FormallySmooth N` is, at
`RequestProject/Bridge.lean:310`, *defined* as `Admissible → FormallySmooth N`.

So the theorem is, after unfolding:

> `A → (A → B) → (B → C) → D → E → (C ∧ D ∧ E)`

for an arbitrary proposition `A`, arbitrary predicates, and arbitrary
categories. The proof term is the obvious one. **The extension property — the
entire content of Vasiu's theorem — is the hypothesis `hep`.** Smoothness is
obtained by applying two assumed implications to an assumed arbitrary
proposition.

`abelian_main` (`:209`) has the same shape and the same "status: proved" label.

To its credit, `preabelian_conditional` (`:239`) is labelled conditional and its
docstring is honest. That makes the other two labels worse, not better: the
module demonstrably knows the distinction and does not apply it.

**Impact.** The most prominently named module in the repository asserts that
Vasiu's Theorem 1 and Theorem 2 are proved. What is proved is a repackaging of
five hypotheses into a three-field structure, over objects that need not be
schemes. This is not a weak formalization of the theorem; it is not a
formalization of the theorem.

### N02. `Framework.IsICM` is a documented fragment

`RequestProject/Framework.lean:80`:

```lean
structure IsICM (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    (Sh : Gen) (N : Sch) : Prop where
  smooth : Smooth N
  ep : HasEP genFib Healthy N
  gen : Nonempty (genFib.obj N ≅ Sh)
```

Its own docstring states the omission plainly:

> "The finite-type / finite-étale-tower / Hecke-equivariance clauses concern the
> level tower and are **recorded in the docstrings** of the relevant statements;
> the three properties that carry the *logical* content ... are collected here."

A clause recorded in a docstring is not formalized. Vasiu's Definition 3.2.3
requires the away-from-`p` group action, its continuity, generic equivariance,
and the smooth finite-type quotient presentation. None is present. This is the
same defect as F03, one abstraction level higher and in the module that the
layout document calls the capstone.

### N03. GST corollaries as propositional logic

`RequestProject/Conditional/GSTProEtaleAndDnHApplication.lean:115`:

```lean
theorem gst_corollary_8_2_3
    {FiniteLevelsCompatible EveryFiniteTransitionFiniteEtale
      NormalizationIsInverseLimit LowerRegularFormallySmooth
      ExtensionPropertyAscends FiniteLevelQuotientsExist
      FiniteLevelQuotientsSmoothFiniteType NormalizationProEtale
      UpperRegularFormallySmooth ExtensionProperty SmoothFiniteTypeQuotients
      IsIntegralCanonicalModel : Prop}
    ...
```

Thirteen bare `Prop` variables, a record of proofs of some of them, five assumed
implications, and a conjunction as conclusion. The proof is five applications of
modus ponens.

This is the `BARE_PROP_PLACEHOLDER` architecture. `CorrectedPreabelianTransferSourceData`
claims it was eliminated — "there is no `Prop` field with a witness anywhere in
the carrier". That claim is true of that one carrier and false of the
repository: this module is live and named for a source corollary.

## 5. There Is No Single Object and No Single Endpoint

### N04. Four incompatible "integral canonical model" notions

| Definition | Location | Objects | Clauses |
|---|---|---|---|
| `Framework.IsICM` | `Framework.lean:80` | arbitrary categories | 3 |
| `ICMGeometry.IsIntegralCanonicalModel` | `IntegralCanonicalModelGeometry.lean:357` | actual `Scheme` | test-class relative |
| `IsFullPrimeToPCanonicalModel` | `FullPrimeToPCanonicalModel.lean:104` | actual `Scheme` | 5 (F03) |
| `ModelGeometryBoundary.IsIntegralCanonicalModel` | `CorrectedPreabelianTransferSourceData.lean:368` | caller-supplied `Prop` | 0 |

plus bare `Prop` variables of that name in `GSTProEtaleAndDnHApplication`.

Extension property likewise exists as `Framework.HasEP` (arbitrary categories),
`ICMGeometry.HasExtensionProperty` (actual schemes), and
`Va3LevelThreeExtensionProperty`.

None of these is Vasiu's Definition 3.2.3. Two of them *are* related:
`ICMGeometry.IsIntegralCanonicalModel.toFullPrimeToP` and
`IsFullPrimeToPCanonicalModel.toIsIntegralCanonicalModel_of_smooth`
(`StandardModularVa3FullObjectPredicate.lean:122`, `:133`) convert between the
second and third, the latter conditionally on smoothness. That is genuine work
and is not criticised here.

The `Framework.IsICM` of the capstone is related to **nothing**. It occurs in
exactly four modules — `Framework.lean`, `Main.lean`, `Descent.lean`,
`GoingUp.lean` — all inside the abstract island of N05, and no theorem connects
it to any predicate about actual schemes. So the object whose theorems are
labelled "status: proved" is formally unrelated to the object the rest of the
repository works on.

A reader asking "did the project prove `X` is an integral canonical model?"
cannot be answered without first asking which of four predicates is meant.

### N05. No endpoint: measured import structure

Transitive import closures, computed over all 1071 modules:

```
total modules                        1071
root modules (imported by nothing)    175

Main closure                          165   (Vasiu/ modules inside:   0)
TargetMSpine closure                  130   (Vasiu/ modules inside:   9)
Production closure                    466   (Vasiu/ modules inside: 270)

Main ∩ Production                       2
TargetMSpine ⊆ Production            true
modules in none of the three          442
```

Read these numbers directly:

- The capstone reaches **none** of the modular production work.
- The capstone and the production chain share **two** modules.
- **41%** of the repository is in no capstone at all.
- There are **175** modules that nothing imports — 175 candidate "top-level
  results", with no designation of which is the theorem.

`lakefile.toml` globs `RequestProject.+`, so everything compiles and nothing is
designated. A green `lake build` therefore certifies 1071 modules individually
and certifies no endpoint.

### N14. The layout document is stale in a way that matters

`docs/PROJECT_LAYOUT.md` states: "`RequestProject/Main.lean` is the capstone: it
transitively imports 163 of the 569 modules — the ones on the assembled critical
path."

Measured: 1071 modules, closure 165, and the closure contains no `Vasiu/`
module. The count is stale by roughly a factor of two, and the phrase "the
assembled critical path" is false: the critical path claimed everywhere else in
the repository runs through `RequestProject/Vasiu/`, which `Main.lean` never
imports.

### N13. `CURRENT_FRONTIER.md` has 17 frontiers

`grep -c "^# Current Frontier" CURRENT_FRONTIER.md` returns **17**. The file is
append-only and self-contradictory; its first section says "K-CERT is **not**
closed", which is the most accurate completion statement found anywhere in the
repository, and it is buried under sixteen successors.

## 6. Source-Fidelity Findings from Vasiu's Own Later Papers

The commissioning question was: for theorems Vasiu deferred, check the later
papers. The repository carries a complete local corpus at
`references/vasiu/` (17 arXiv sources, `catalog.tsv`). Two results are material.

### N06. The target theorem is starred in the source

`Va3_src/Va3_2003.tex:538` proclaims `Theorem 2.*` — with the star.
`:548` explains:

> "The paper contains a complete proof of Theorem 2 for the abelian case, while
> the last step (6.1.2) needed for the proof in the case of Shimura varieties of
> preabelian type which are not of abelian type **will be presented in [Va3]**,
> as it requires the formalism of smooth toroidal compactifications... **Warning:
> the labeled results are proved here entirely for the abelian type and for the
> generic situation.**"

`:4552` proclaims `6.1.2.* Theorem`, and `:4559` states "A complete proof of
6.1.2 will be presented in [Va3]." `:4562` defines the generic situation as
"working with a prime ... which is big enough, with an upper bound depending
only on `(G,X)`".

Inside `Va3_2003.tex`'s own bibliography (`:5688`), `[Va3]` is:

> A. Vasiu, *Toroidal compactifications of the integral canonical models of
> Shimura varieties of preabelian type*, **to be published**.

That manuscript is **not** in the repository corpus, and no published version
appears in the 2008 survey's bibliography.

**Status of the deferrals, as far as this corpus determines:**

| Source label (in Va3-2003) | Content | Did it appear? |
|---|---|---|
| `[Va2]` | Points of ICM, p-divisible groups | Partly: `math/0104152` "First Part"; no Part II. The Faltings-gap correction it was to carry appeared instead as Prop. 4.1 of the purity paper `math/0209095` — **in corpus** |
| `[Va3]` | Toroidal compactifications; **complete proof of 6.1.2** | Not under that title. The mathematics appears in the *Good Reductions* series: `math/0311042` (preabelian, `p >= 3`, with type restrictions) and `0707.1668` / `0712.1572` (Hodge I/II, proving Milne's conjecture for **abelian type in arbitrary unramified mixed characteristic**) — **all in corpus** |
| `[Va4]` | Examples of Shimura varieties | No paper of that title |
| `[Va5]` | `p = 2`, `p = 3` theory | Partly: `math/0307205` + `math/0606698`, integral models in mixed characteristic `(0,2)`, hermitian orthogonal PEL type — **in corpus** |
| `[Va6]` | K3 moduli / Shafarevich; introduces the ICM terminology used at `:4942` | No trace on arXiv |

**Correction, recorded deliberately.** An earlier draft of this section asserted
that these manuscripts never appeared. That was wrong. It was reached from a
single summarised fetch of the author's homepage rather than from the record;
the full arXiv listing runs to 49 entries and the deferred mathematics was
substantially completed by Vasiu himself, in papers this repository already
holds. The finding is therefore **not** "the target theorem is unavailable"; it
is "the formalization is sourced against the 2003 starred paper instead of the
later papers that complete it".

One genuine residue remains. `math/0311042:538` routes the abelian-to-preabelian
passage through "[Va5, 7.9.3]", which in *that* paper's numbering is
*Generalized Serre-Tate Ordinary Theory*. The corpus holds GST v4, whose section 7
runs only to **7.5**; there is no 7.9.3, and GST v4's own section 1(c) describes
extending to preabelian type as **"future work"**. So the cited location is not
verifiable in the held version, and `math/0311042`'s own promised Part II
(toroidal compactifications, `p <= 3`) has no arXiv successor.

**Impact.** The project's Target M is Vasiu's Theorem 2, and it is sourced
against the one paper in which that theorem is starred. The repository *does*
record the star twice — `SOURCE_LEDGER.md:152` writes `[Va3, Thm. 6.1.2*]`, and
`Main.lean:225` mentions "the source's *starred* status" — but neither the
modular production chain nor `TargetMConclusion` carries the abelian-type or
large-`p` restriction, and no module cites the later papers that remove it.

The repair is **re-sourcing, not new mathematics**: point the target at
`0712.1572` (abelian type, arbitrary unramified mixed characteristic) and
`math/0311042` (preabelian, `p >= 3`), both already in `references/vasiu/`, and
state honestly whatever restriction genuinely remains.

### N07. The formalization's one healthy-regular constraint cites a corrected proof

`ICMGeometry.HealthyRegularTestClass` has exactly one field of content:

```lean
  /-- Faltings' theorem [Va3, 3.2.2 1), 3.2.17] ... -/
  healthy_of_smooth : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O), Smooth fY →
    IsHealthyRegular fY
```

The citation `[Va3, 3.2.2 1), 3.2.17]` appears 13 times across the Lean sources.

Vasiu, *A Purity Theorem for Abelian Schemes*, Michigan Math. J. **52** (2004)
— held in this repository at
`references/vasiu/extracted/purity-abelian/source.tex:258` — states:

> "a result of Faltings states that `Y` is healthy and `p`-healthy regular,
> provided it is formally smooth over `O` (see [Mo, 3.6] and **[V, 3.2.2(1) and
> 3.2.17], a correction to step B of which is implicitly achieved here by
> Proposition 4.1**)."

and at `:355`:

> "For `p > 2`, Lemma 3.1 was proved by Faltings using Raynaud's theorem (see
> [Mo, 3.6] and **[V, 3.2.17, Step B]**)."

The 2008 survey is blunter
(`references/vasiu/extracted/three-methods/source.tex:503`):

> "there has been a gap in Faltings work (including his book with Chai) and that
> consisted exactly in the part of taking sections (**Faltings erroneous argument
> was reproduced in the third paragraph of [Va1, Step B, Subsubsect. 3.2.17]**).
> The gap was corrected only in [Va2] using two proofs..."

where, in that paper's numbering, `[Va1]` is the preabelian paper this project
calls Va3 and `[Va2]` is the purity paper.

**Impact.** The single load-bearing external constraint of the whole EP layer is
justified by pointing at a section whose Step B its own author reports as
reproducing an erroneous argument, corrected elsewhere. The correction —
Proposition 4.1 of `math/0209095` — **is in this repository** and is never
cited. Nothing in the Lean is thereby false (the field is an assumption, and the
corrected statement is true), but the provenance recorded in 13 docstrings is
wrong, and a reader auditing the boundary is sent to the wrong page.

This is the most concrete answer to the commissioning question: a theorem Vasiu
deferred/corrected **was** later filled in, the filling **is** in the project
folder, and the formalization does not know it.

### N08. Three incompatible `[Va*]` numbering systems

| Label | Va3-2003 bibliography | Three-Methods (2008) bibliography |
|---|---|---|
| `[Va1]` | 1994 Princeton thesis | **the preabelian paper itself** |
| `[Va2]` | Points (to be published) | A purity theorem for abelian schemes |
| `[Va3]` | Toroidal compactifications (to be published) | ICM of unitary Shimura varieties |
| `[Va4]` | Examples (preprint) | Projective integral models, compact factors |
| `[Va5]` | `p=2,3` theory (to be published) | A motivic conjecture of Milne |
| `[Va6]` | K3 moduli / Shafarevich (to be published) | Extension theorems for reductive group schemes |

The project's own key, "Va3", matches neither: in the 2008 numbering the paper
is `[Va1]`, and in its own bibliography `[Va3]` is a different, unpublished
manuscript. This is live, not pedantic: the docstring of
`Va3Lemma623TransferTheorem` says GST deduces its claim "from the proof of
either `[Va3, Lem. 6.2.3]` or `[Va6, Prop. 2.4.3]`" without stating whose
numbering is meant. Under Va3-2003's own key, `[Va6]` is the K3 moduli paper.

### N09. `Va3Lemma623TransferTheorem` does not state Lemma 6.2.3

Va3-2003 `:4705`, in full:

> **6.2.3. Lemma.** Let `(G_i,X_i,H_i,v_i)`, `i=1,2`, be two quadruples with
> `G^der = G_1^der` and such that they have the same adjoint quadruple. ... Then
> `Sh_p(G_1,X_1,H_1)` exists and has the EP **iff** `Sh_p(G_2,X_2,H_2)` exists
> and has the EP. Assuming the existence of these integral models, the connected
> components of the extension to `O_{(v_1)}^sh` ... are isomorphic to the
> connected components of the extension to `O_{(v_2)}^sh` ...

The Lean structure of that name instead carries hypotheses about reflex-field
inclusions, a central isogeny and a pro-étale cover, and concludes the existence
of `M₂`, `U`, an open **and** closed immersion, a pro-étale `n`, a normalization
property and an ICM property. That is GST §8.2.4's claim, which the docstring
says elsewhere. It is not Lemma 6.2.3's statement: no `iff`, different
hypotheses, different conclusion, and the strict-henselization component clause
absent.

Naming a different proposition after a source lemma is the drift pattern the
first audit called "endpoint drift", applied to the one external theorem on
which the whole spine rests.

## 7. Vacuity and Circularity

### N10. The non-vacuity witnesses are degenerate

`RequestProject/Conditional/FullPrimeToPHeckeICM.lean:287`:

```lean
def trivialFullPrimeToPICM (T : HealthyRegularTestClass ℤ_[5]) :
    FullPrimeToPICM PUnit ℤ_[5] T where
  model := baseScheme ℤ_[5]
  modelStructure := 𝟙 _
  ...
```

The group is `PUnit`. The model is `Spec ℤ_[5]`. The structure morphism is the
**identity**. All quotients are the model; all transitions are identities.

The docstring concludes: "In particular the derived theorem
`model_extensionProperty` is not vacuous."

That inference does not hold in the sense the reader will take it. It
establishes that the predicate is inhabited. It establishes nothing about
whether the *modular* instance exists, and the extension property of the
identity morphism of a base scheme is not evidence about the extension property
of a Shimura model. `RequestProject/Audit/TrivialAE3Model.lean:109` uses the
same pattern with `𝔾ₘ`.

Passing once is not evidence. A non-vacuity witness is worth its name only when
a *negative control* accompanies it — an instance the predicate must reject. No
such control was found for these carriers.

**The decisive question remains open:** no unconditional inhabitant of
`ActualModularPrimeToPTowerSource` / `ActualModularPrimeToPSource` exists in the
repository. `StandardModularActualPrimeToPTower.lean:227` (`toSource`) is a
*reduction*: it derives `model_flat` and `model_surjective` from the other
clauses and passes the rest through. Everything hard — `levels`,
`isSmoothTower`, `isProEtaleAtBaseLevel`, `isLimitOfLevels`,
`levelwiseExtension`, `levelThreeIso` — remains a field.

### N11. The production datum assumes its own conclusion

`RequestProject/Vasiu/StandardModularVa3PrimeToPFullProduction.lean:219`,
`ofPrimeToPFull`, takes among its explicit arguments:

- `baseModel_isICM : ... .IsIntegralCanonicalModel ... X.model`
- `coverModel_isICM : ... .IsIntegralCanonicalModel ... coverPresentation.model`
- `coverPresentation : CoverModelPresentation ...`
- `toBase_etale`, `toBase_surjective`, `coverModel_connected`

and returns `ActualModularProductionInput`. The integral-canonical-model
property of both models is an input to the datum whose downstream theorem
concludes an integral-canonical-model property. This is F09 stated at the
signature: the production interface is a transport, and the two ICM facts it
transports are exactly the facts the program exists to prove.

### N12. The ramification hypothesis is prose

`HealthyRegularTestClass (O : Type u) [CommRing O]` is parameterised by an
arbitrary commutative ring. Faltings' theorem needs a DVR of mixed
characteristic with `e ≤ p − 2`. The docstring says so and argues that in the
source's situation (`O = O_(v)`, `e = 1`, `p ≥ 3`) the constraint is correct.
The *type* says nothing. Because `IsHealthyRegular` is itself an arbitrary
predicate, the structure is trivially inhabited by `smoothTestClass`, so the
"Faltings constraint" constrains nothing. Combined with F04 (smooth-only tests
presented as healthy-regular EP) this means the EP layer's arithmetic content is
entirely in prose.

## 8. On the K(3) Question

The first audit flagged, as F05, that `actualBaseLevel` and `actualLevelThree`
are the same principal level `K(3)^p`, while
`not_hasExtensionProperty_modularIntegralLevelThreeModel` refutes EP for the
integral level-three model for **every** test class `T` and every `p ≥ 5`. It
correctly declined to call this a proved contradiction.

This pass attempted the derivation and confirms it does not go through, for a
specific and recordable reason:

- `levelwiseExtension` quantifies only over generic maps of the form
  `u ≫ genericFibreMap (levels H).proj`, i.e. maps that **factor through**
  `genericFibre 𝓜`. `HasExtensionProperty` quantifies over *all* generic maps
  into `genericFibre (levels H).structMor`.
- To close the gap one needs every such map to lift to the full model's generic
  fibre — which is precisely the arithmetic content (lifting level structure at
  all prime-to-`p` levels) and can genuinely fail.
- The repository contains only the existence-half converse
  (`ProEtaleEP.levelwise_of_hasExtensionProperty`,
  `ProEtaleExtensionPropertyDescent.lean:207`). There is **no** EP-descent
  theorem from the total space of a pro-étale cover to its quotient, which is
  what would complete the contradiction.

So the carrier is **not** provably empty, and it is **not** shown inhabited. It
sits in the worst position for a completion claim: an unfalsified, unverified
hypothesis at the exact index the program designates as good. The relevant
repair is the one the first audit named — separate the good level from the
comparison level — and this pass adds that the missing EP-descent theorem should
be stated with its test-class hypotheses before anyone attempts either direction.

## 9. What This Audit Does *Not* Establish

1. **No proved falsehood.** Nothing in the repository was shown to be a false
   theorem. Every defect is a naming, indexing or object-substitution defect.
2. **No emptiness proof.** See §8.
3. **No claim that the mathematics is worthless.** The corpus contains large
   amounts of correct, reusable work: the adelic topology layer, the
   level-three no-EP theorem (a genuine, sharp, negative result with an explicit
   witness), the cyclotomic and component-geometry material, the tower and
   inverse-limit infrastructure, and the base-change/kernel algebra.
4. **No judgement of intent.** Every finding is a property of a signature.
5. **Not a full re-derivation.** Modules outside the inspected boundaries were
   not re-audited theorem by theorem.

## 10. Build Result

A whole-project `lake build` (target `RequestProject`, glob
`RequestProject.+`) was launched at the start of this audit and was **still
running after 01:52:43**, with **969 of 1071** `.olean` files produced and no
errors emitted to that point. The modules still elaborating at the cut-off were
the heavy modular ones (`StandardModularWeierstrassFibre`,
`StandardModularFineLevelThreeUniversalProperty`,
`ModularCurveSpecialPointTorus`, `AE3RepresentedFamilyOverlapComul`, …).

Two observations, both relevant to how completion is assessed here:

1. **No error had appeared.** On the evidence to the cut-off the repository
   compiles. That is consistent with §1: the defects in this report are
   semantic, and a green build is not evidence against any of them.
2. **A whole-project build is not a usable verification gate at this size.**
   1071 modules, over an hour and a half without finishing, with no designated
   endpoint target (§N05) means "the build is green" cannot be checked cheaply
   and, when it is checked, certifies 1071 modules individually and no theorem.
   This is a second-order consequence of R0a: naming the endpoint would also
   give the project a build target worth gating on.

Note the methodological point of §1: whatever the build finally reports, it
bears on none of N01–N14. All fourteen are compatible with a completely green
build, and that is the problem they describe.

## 11. Repair Order

The first audit's R1–R5 stand. This pass adds four items that must come first,
because R1–R5 cannot be checked while they are open.

### R0a. Name the theorem

Write down, in one file, the single Lean proposition that is the project's
claim. Not a carrier, not a predicate family — a proposition. Until that exists,
"complete" is not a well-formed assertion about this repository.

### R0b. Retire or relabel the abstract capstone

`Main.lean`'s `hodge_main` and `abelian_main` must lose the phrase "status:
proved", or move to a clearly marked `Skeleton/` area, or be instantiated at
`AlgebraicGeometry.Scheme` with `Healthy` and `Smooth` the actual predicates.
`Framework.IsICM` must either gain the tower and equivariance clauses or be
renamed to something that does not read as Vasiu's definition. Same for
`gst_corollary_8_2_3` and the bare-`Prop` family.

### R0c. Collapse the definitions

Pick one `IsIntegralCanonicalModel` and one `HasExtensionProperty`. Prove
implications between the survivors and the ones being retired, or delete the
retired ones. Four incompatible definitions of the goal is not a frontier
problem; it is a specification problem.

### R0d. Fix the source ledger against the corpus

- Re-source Target M against `0712.1572` and `math/0311042` rather than the
  starred 2003 statement, and propagate whatever restriction genuinely remains
  into every statement that claims the theorem.
- Re-cite `healthy_of_smooth` to *both* `[V, 3.2.17]` **and** the correction,
  Proposition 4.1 of `math/0209095`, which is in `references/vasiu/`.
- Fix one `[Va*]` numbering system and state which, at every citation.
- Rename `Va3Lemma623TransferTheorem` to what it states, or restate it as
  Lemma 6.2.3.

### R0e. Negative controls before any further non-vacuity claim

For each carrier with a "non-vacuity witness", add an instance the predicate
must **reject**, and check that it does. A witness with no negative control
proves inhabitation and is routinely misread as proving adequacy — `PUnit` over
the identity morphism is the current state of the art in this repository.

## 12. Bottom Line

The first audit's warning was that the project risks "proving increasingly
sophisticated theorems about a progressively altered substitute for Vasiu's
objects."

This pass found that the substitution has already happened at the top. The
module that carries the source's theorem names proves them for arbitrary
categories; the definition it proves them against is a three-clause fragment by
its own admission; the corollaries of the neighbouring module are propositional
logic over bare `Prop`s; there are four definitions of the goal and 175
candidate endpoints; and on the source side the target theorem is starred while
the one constraint holding up the extension-property layer cites a proof its
author later corrected — using a correction that is sitting in this repository.

None of this is visible to a build. All of it is visible in the signatures.

**A completion claim is not currently well-formed for this repository, because
the repository does not yet state what it would mean.**

---

## 13. Corrections After Source-Trace Review (same day, later)

`VASIU_SOURCE_REQUIREMENTS_VS_IMPLEMENTATION_DRIFT_2026-09-20.md` traced the
disputed blockers back to the sources and found that this report conflated three
distinct causes of a Lean/source mismatch:

1. the source requires X and the Lean does less — **genuine drift**;
2. the source requires X and the Lean does X, but encodes it in a way I misread
   — **my error**;
3. the source does not require X and I demanded it — **mistaken prescription**.

Each correction below was re-verified here directly against the tree and the
sources, not accepted on report.

### Withdrawn: N04's "zero-clause" row (my error, and worse than reported)

`ModelGeometryBoundary` is declared **once**, at
`CorrectedPreabelianTransferSourceData.lean:1367`, with exactly four fields:
`healthyRegularTestClass`, `genericShimuraVariety`,
`genericShimuraVariety_testClass`, `finiteMapFunctoriality`.
`IsIntegralCanonicalModel` is not a field at all: it is a `def` at `:1466`
expanding to an actual generic-fibre isomorphism together with
`ICMGeometry.IsIntegralCanonicalModel`, and `icm_smooth`, `icm_surjective`,
`icm_extensionProperty` are **theorems** proved from it.

The structure this report quoted — with abstract `IsProEtaleCover`,
`proEtale_of_etale_surjective`, `IsNormalizationOfIn`,
`IsIntegralCanonicalModel` and `icm_smooth` fields — does not exist anywhere in
the tree: `grep` for `proEtale_of_etale_surjective` and for `IsProEtaleCover :`
as a field returns nothing. That was a stale reading carried in from an earlier
checkpoint and presented as current.

Consequence: the ICM count is **three** real predicates, not four, and two of
them already have proved conversions. The finding reduces to "scope is not
stated where one predicate is used for another", which is real but far smaller.

### Withdrawn: N11's circularity claim

`Va3_2003.tex:2097` (3.4.1) begins "We assume that `(G_1,X_1,H_1,v_1)` has a
normal integral model"; `:4546` (6.1.1) begins "Let `(G,X,H,v)` be a quadruple
... **having an integral canonical model**". The source's own transfer setup
assumes an ambient integral canonical model. `baseModel_isICM` is therefore
source-faithful, not circular. Only `coverModel_isICM` is an undischarged output
of the going-up construction. Severity drops from Critical to one named
obligation.

### Withdrawn: N06's "no module cites the later source"

The Lean cites GST §8.2.4 in **43** places, and `SOURCE_LEDGER.md:152` records
that §8.2.4 completes `[Va3, Thm. 6.1.2*]` for `D_n^H`, `n >= 4`, `p >= 5`. The
claim that no module cites a later source removing the restriction is false.
Combined with the earlier correction in §6, N06 survives only as: the target's
residual scope is not carried in the *statements*, though it is recorded in the
ledger.

### Withdrawn: the K(3) suspicion (F05 amplification and §8 framing)

*Good Reductions, Part I* §1.1 fixes `N >= 3` relatively prime to `p`, and §2.1
states that `M_r` is a pro-finite pro-étale cover of
`M_r/K(N)^{(p)} = A_{r,1,N}`. So `N = 3` at `p >= 5` is an explicitly permitted
good finite quotient, and EP is a property of the **limit**, not of the finite
quotients. `not_hasExtensionProperty_modularIntegralLevelThreeModel` is
therefore exactly what the source predicts — a correct and useful theorem, not
an obstruction. §8's "worst position for a completion claim" framing is
withdrawn. Vasiu also constructs the ambient as an inverse limit, so any
prohibition on that construction is likewise unfounded.

### Reclassified: N12, N07, N05

- **N12** — an abstract class over an arbitrary `CommRing` does not assert
  Faltings' theorem for every ring; the inclusion field is a *constraint on
  admissible test classes*, satisfied definitionally by `smoothTestClass`. No
  false statement is proved. Naming/scope defect only. Medium → Low.
- **N07** — the 13 stale citations remain stale, but the assumed statement is
  true and its correction is in the corpus. This is a provenance defect, not a
  mathematical one. Critical → Medium.
- **N05** — "no designated endpoint" stands and is actionable. The orphan count
  does **not** measure wasted mathematics or remaining proof work, and should
  not be read that way.

### Surviving as genuine source drift

F01 (level-blind boundary), F02 (full generic fibre identified with the fixed
level-three object; base compatibility supplied instead of Hecke equivariance),
F04 (smooth-only tests presented as healthy-regular EP, no converse), F11 and
F12 (whole-cover connectedness and global étaleness are *stronger* than the
source's componentwise/pro-étale requirements; the endpoint retains finite-level
`Smooth`/ICM semantics). N01–N03 survive as **labeling** findings: abstract
categorical lemmas are legitimate mathematics, and the defect is their use as
evidence of a stronger endpoint, not their existence.

### Methodological note

My worst errors here share one mechanism: **inferring that a predicate is
contentless from the shape of a structure's field list, without following the
definition that instantiates it** — and, in one case, doing so from a reading
taken at a different checkpoint. That is the same failure mode this report
attributes to the formalization: judging by signature shape rather than by what
the signature means. A hostile audit is not exempt from its own standard.

---

## 14. Complete Source-to-Lean Census of `Va3_src/Va3_2003.tex`

This section replaces opportunistic spot-checking with an exhaustive census of
every numbered result in the designated source paper.

### 14.1 Method (reproducible)

Every `\Proclaim{N.N.N. Type.}` block was extracted from `Va3_2003.tex`
(277 numbered items). Every `[Va3, ...]` citation was extracted from the 1071
Lean modules (846 citation sites) and its section numbers normalised. A source
item counts as **cited** if its number, or a refinement of it, appears in any
citation. "Cited" is a necessary, not sufficient, condition for being
represented.

### 14.2 Coverage

| Quantity | Value |
|---|---|
| Numbered items in the source | **277** |
| Distinct source sections cited anywhere in Lean | **32** |
| Citation sites in Lean | 846 |
| Items **cited** | **33 / 277 (12%)** |
| Items **never cited** | **244 / 277 (88%)** |
| Hard results (Theorem/Lemma/Prop/Corollary/Definition/Fact/Claim) | **68** |
| Hard results cited | **11 / 68 (16%)** |
| Hard results never cited | **57 / 68 (84%)** |
| Theorems cited | **1 of 13** (only 6.1.2) |

Citations are concentrated on one item: **473 of 846 cite 3.2.3** (the ICM
definition). The next four are 6.1.2 (77), 3.2.3.3 (87 sites), 6.2.3 (50),
§2.1 (56).

**The paper's headline theorems are cited nowhere.** `Theorem 0`, `Theorem 1`
(stated twice, `:218` and `:515`), `Theorem 2*` (`:538` — the project's target)
and `Theorem 3*` (`:560`) have zero citation sites in the Lean. The
`thm:hodge-main` / `thm:abelian-main` labels in `Main.lean` refer to a different
document's numbering, not to this source.

### 14.3 The 11 cited hard results, with fidelity verdict

`V` = verified in this pass; `C` = citation context inspected only.

| Source | Type | Sites | Verdict |
|---|---|---|---|
| 2.4 | Definition (maps of Shimura pairs) | 16 | **DRIFT** (V) — `MapsDatum` excludes three directions by `False`; `packageMap` dispatches on datum labels and never uses the actual group morphism |
| 2.11 | Definition (smooth subgroups) | 1 | **Not formalized** (V) — quoted in a docstring in `FiniteEtaleTower`; no corresponding predicate |
| 3.2.2.1 | Proposition (healthy ascent along formally étale DVR ext.) | 21 | **Assumed** (V) — content is the `ascend` field of `HealthyRegularBaseChangeTheorem`; proved only for the smooth class |
| 3.2.2.3 | Corollary (healthy-regular stability) | 4 | **Assumed** (V) — same named boundary |
| 3.2.13 | Fact (normal integral model descent) | 12 | **Cited; representation not verified** (C) |
| 3.2.3 | Definition (**integral canonical model**) | 473 | **DRIFT** (V) — represented by three non-equivalent fragments; none carries the away-from-`p` group action, its continuity, generic equivariance, or the smooth finite-type quotient presentation |
| 3.2.3.3 | Proposition (WEP/SEP base change) | 87 | **Substantially represented** (V) — `hasExtensionProperty_baseChange`, `hasExtensionProperty_descent` and the descent lemmas are real theorems; the healthy-regular ascent is a named boundary proved for the smooth class |
| 3.4.1 | Proposition (EP of the normalized closure) | 22 | **Conditional reduction** (V) — `hasExtensionProperty_normalization` reduces EP to ambient EP plus `NormalizationLiftsHealthyRegular`, which is undischarged |
| 3.4.4 | Corollary | 3 | **Cited in docstrings** (C) |
| 3.4.5.1 | Proposition | 1 | **Not formalized** (V) — docstring quotation in `FiniteGroupQuotientTransition` |
| 6.1.2 | Theorem (starred) | 77 | **Assumed, not proved** (V) — enters as hypothesis fields (`coverModel_isICM`, `normalization_isNormalization`, `coverModel_connected`); starred in the source |
| 6.2.3 | Lemma (transfer) | 50 | **DRIFT / misattribution** (V) — `Va3Lemma623TransferTheorem` states GST §8.2.4's conclusion (existence of `M₂`, `U`, open+closed immersion, pro-étale, normalization, ICM), not 6.2.3's `iff` about EP-existence for two quadruples with the same derived group, and omits the strict-henselization component clause |

### 14.4 Drift register from the census

Newly established by this census, over and above F01–F17 and N01–N14:

| ID | Severity | Finding |
|---|---|---|
| **C01** | Critical | The source's headline theorems (Theorem 0, 1, 2\*, 3\*) are cited by **no** Lean module. The project's stated target, Theorem 2, has no representation to audit |
| **C02** | Critical | **57 of 68** hard results are never cited. Whole chapters carry no representation: 5.1, 5.7.1 (Theorems), 5.8.1 and 5.8.3 (the good-embedding definitions named as a project boundary), 6.2.2, 6.4.1\*, 6.4.2, 6.4.4\*, 6.5.1.1 (Theorems), and the 6.4.x corollary chain |
| **C03** | High | **56% of all citations (473/846) point at a single item, 3.2.3**, which is itself represented only by fragments. Citation density is not coverage |
| **C04** | High | Va3 2.4 (maps of Shimura pairs) is represented by a label-dispatch table that excludes three map directions by `False`, i.e. definitional exclusion in place of a nonexistence proof |
| **C05** | High | Of the 11 cited hard results, **2 are assumed as boundary fields**, **2 are docstring quotations with no predicate**, **1 is a conditional reduction with an undischarged hypothesis**, **2 are drifted**, and **1 (3.2.3.3) is substantially represented** |

### 14.5 What the census credits

`3.2.3.3` and its surrounding base-change/descent theory in
`ICMExtensionPropertyBaseChange.lean` are genuine, non-trivial, correctly
attributed formalization, with the one external input named honestly as
`HealthyRegularBaseChangeTheorem` and *proved* for the smooth and étale cases
(`healthyRegularBaseChange_smooth`, `healthyRegularBaseChange_etale`). The
§2.1 topological-group clauses are likewise proved rather than assumed. These
should not be disturbed by any repair.

### 14.6 Caveats

- "Never cited" means no `[Va3, N]` citation exists. A result could in principle
  be formalized without citing its number; spot checks found no such case among
  the uncited Theorems, but this was not exhaustively excluded.
- Rows marked `C` had only their citation context inspected.
- This census covers `Va3_2003.tex` only. The project also leans on GST
  (`GST_src/ST.tex`, 43 citation sites, §8.2.4 load-bearing) and on the later
  Good Reductions papers; those were not censused item by item.

---

## 15. Correction: the "absent library" premise was false

Section 14's cost reasoning rested on Mathlib having **zero** abelian schemes,
p-divisible groups and Néron models, and therefore on Vasiu's critical path
being gated by a Mathlib-scale library that does not exist. That was measured
against Mathlib alone and is wrong as an estimating input.

`~/Downloads/fermats-last-theorem-main.zip` is a **complete, kernel-verified
Lean 4 proof of Fermat's Last Theorem**: 60,475 modules, `fermat_last_theorem`
depending on exactly `propext, Classical.choice, Quot.sound`, re-checked by
`leanprover/comparator` and independently by the `nanoda` kernel
("Checked 1052234 declarations with no errors"), with no `axiom`, `sorry`,
`native_decide`, `unsafe` or `partial def`. Apache 2.0.

Filename census of that corpus:

| Theory | Files |
|---|---|
| Abelian (incl. `PolarisedAbelianScheme`, `AbelianSchemePropertyBundle`) | 868 |
| Néron | 1008 |
| Good reduction | 1413 |
| Moduli | 1042 |
| p-divisible | 333 |
| Formally smooth | 168 |
| Dieudonné | 114 |
| Shimura | 88 |

`PolarisedAbelianScheme` is a genuine structure over actual `Scheme`s carrying a
`RelativeGroupLaw`, commutativity, an `AbelianSchemePropertyBundle` (whose
`proper` field feeds Mathlib's `IsProper`), a Krull-dimension fibre condition
and independent torsion sections. Theorems are proved from it.

This repository **already reuses** that donor — see `FLT_REUSE_LEDGER.md`,
`third_party/fermats-last-theorem/`, and the 42 modules in
`RequestProject/External/FLT/` — but only for adelic local compactness, period
uniformization, Eisenstein identities, torsion modularity, an open-immersion
criterion, Henselian étale lifting and affine Weil restriction.

### What is still absent

A filename search of the donor finds **zero** files for:
`AbelianSchemeExtend`, `ExtensionOfAbelian`, `PurityAbelian`, `Codimension`,
`NeronOgg`, `Shafarevich`, `SemiAbelian`, `Crystal`.

That matters precisely: Vasiu's *healthy regular* is **defined** by extension of
abelian schemes across closed subsets of codimension ≥ 2. The donor supplies the
abelian schemes; it does not supply the extension/purity theorem that the
definition needs. That theorem is Vasiu's own purity paper (`math/0209095`,
Prop. 4.1 and Thm. 1.3), which is in `references/vasiu/`.

Caveat: this is a **filename** search. A declaration-level search of the donor's
60,475 modules could still find the content under other names, and should be run
before any schedule is fixed.

### Toolchain gap

| | Lean |
|---|---|
| This repository | **4.28.0** |
| FLT donor corpus | **4.33.1** |
| Imperial `FLT-main` | 4.32.0-rc1 |

Five Mathlib minor versions separate consumer from donor. The project's existing
practice is to back-port minimal dependency closures rather than bump; that is
cheap per item and unbounded in aggregate.

---

## 16. Complete Per-Item Census (supersedes §14's counts)

§14 was incomplete in three ways, all now fixed: its population mis-typed the
most-cited item in the paper, it never checked whether uncited results are
represented **without** citing their number, and two cited rows were unverified.

### 16.1 Corrected population

`\Proclaim` blocks: **328** — **271 numbered**, 57 unnumbered (the headline
`Theorem 0/1/1.1/2*/3*` plus proof-internal Steps, Cases, Claims, Sublemmas).

§14 classified by the parsed type word and so produced "68 hard results" that
**excluded `3.2.3`** — the integral-canonical-model definition, which carries
**473 of the 846 citations**. `3.2.3` is a numbered block titled "Definitions",
not a `\Proclaim{... Definition.}`. The corrected population is all 271 numbered
items, of which **54 uncited ones carry a result-type word in their title**.

### 16.2 Citation coverage (corrected)

| | |
|---|---|
| Numbered items | **271** |
| Cited | **33 (12%)** |
| Uncited | **238 (88%)** |
| Uncited items whose title names a result type | **54** |
| Headline theorems (0, 1, 1.1, 2\*, 3\*) cited | **0** |

Nothing from **Chapter 4** and nothing from **Chapter 5** is cited anywhere.
From Chapter 6 only `6.1`, `6.1.2*`, `6.2`, `6.2.3`.

### 16.3 Representation without citation — the check §14 omitted

Concept searches over all 1071 modules. `B` = represented as a named external
boundary (not proved); `P` = adjacent material only; `NR` = no trace.

**Verdicts: NR 43, P 8, B 3.** So of the 54 uncited named results, **three** are
genuinely represented (as boundaries), eight have adjacent material, and
**43 have no representation of any kind**.

The single most consequential discovery of this pass:

> **The extended extension property (EEP) does not exist in the repository.**
> `grep -rl "EEP"` over `RequestProject/` returns **0 files**.

Va3 defines EEP in 3.2.3(4). Six uncited results are *about* EEP —
`3.5.1`, `5.6.2`, `6.2.2`, `6.2.4`, `6.3.1`, `6.4.2.2` — and none can be
represented while it is absent. `SEP` appears in 2 files and `WEP` in 1, both
only inside the 3.2.3.3 base-change material.

Likewise absent entirely (0 files each): `p-healthy` (3.2.2.3.1),
`strongly smooth` / `quasi-strongly smooth` (3.4.8, 6.2.4.1, 6.4.2.1),
`special quadruple` (3.2.10, 3.2.11), `very good embedding` (5.8.6, 5.8.7),
`formal immersion` (5.6.1).

### 16.4 Per-item verdicts for all 54 uncited named results

| Va3 | Title | Verdict | Evidence |
|---|---|---|---|
| 2.3 | Definition of a (complex) Shimura variety | **B** | Shimura pair/datum: `ShimuraDatumBoundary`, `ActualShimuraDatum` (boundary structure) |
| 2.10 | Definition of special points | **P** | `specialPoint` 20 files |
| 3.1.2.1 | Proposition | **NR** | no trace |
| 3.1.3 | Lemma | **NR** | no trace |
| 3.1.3.1 | Claim | **NR** | no trace |
| 3.1.6 | Lemma | **NR** | no trace |
| 3.2.2.2 | Lemma | **NR** | no trace |
| 3.2.2.3.1 | Definition | **NR** | `p-healthy` 0 files |
| 3.2.10 | Definition | **NR** | `specialQuadruple` 0 files |
| 3.2.11 | Lemma | **NR** | `specialQuadruple` 0 files |
| 3.3.2 | Lemma | **NR** | no trace |
| 3.3.3 | Corollary | **NR** | no trace |
| 3.4.7 | Corollary | **NR** | no trace |
| 3.4.8 | Definition | **NR** | `stronglySmooth` 0 files |
| 3.5.1 | Definition | **NR** | `EEP` 0 files, `ExtendedIntegralCanonicalModel` 0 files |
| 4.1.3 | Lemma | **P** | `Siegel` 21, `dividedPower` 10 (adjacent only) |
| 4.2.2 | Proposition | **NR** | no trace |
| 4.3.10 | Proposition | **NR** | no trace |
| 5.1 | Theorem | **NR** | no trace |
| 5.3.2 | Lemma | **P** | `dividedPower` 10 (adjacent) |
| 5.3.3.1 | Lemma | **NR** | no trace |
| 5.4.8 | Lemma | **NR** | no trace |
| 5.6.1 | Corollary | **NR** | `formalImmersion` 0 files |
| 5.6.2 | Corollary | **NR** | `EEP` 0 files |
| 5.7.1 | Theorem | **P** | `KillingForm` 5, `ZariskiClosure` 16 (adjacent) |
| 5.7.2.1 | Lemma | **P** | `traceForm` 3 (adjacent) |
| 5.8.1 | Definition | **B** | `GoodEmbeddingBoundary.IsGoodEmbeddingWithRespectTo` — abstract Prop field (59 files) |
| 5.8.3 | Definition | **B** | `IsGoodLatticeWithRespectTo` — perfect-form half real, reductive-closure half external (26 files) |
| 5.8.4 | Proposition | **NR** | no trace |
| 5.8.6 | Corollary | **NR** | `veryGood` 0 files |
| 5.8.7 | Corollary | **NR** | `veryGood` 0 files |
| 5.8.8 | Corollary | **NR** | `Milne` 2 files, prose only |
| 6.2.2 | Theorem | **NR** | `EEP` 0 files |
| 6.2.2.1 | Proposition | **NR** | no trace |
| 6.2.2.1.1 | Corollary | **NR** | no trace |
| 6.2.2.2 | Corollary | **NR** | no trace |
| 6.2.4 | Corollary | **NR** | `EEP` 0 files |
| 6.2.4.1\* | Corollary | **NR** | `quasiStronglySmooth` 0 files |
| 6.3.1 | Lemma | **NR** | `EEP` 0 files |
| 6.4.1\* | Theorem | **P** | `preabelian` 83 files, but no theorem of this statement |
| 6.4.2 | Theorem | **P** | `abelianType` 4 files (adjacent) |
| 6.4.2.1\* | Corollary | **NR** | `quasiStronglySmooth` 0 files |
| 6.4.2.2\* | Corollary | **NR** | `EEP` 0 files |
| 6.4.4\* | Theorem | **NR** | no trace |
| 6.4.5 | Lemma | **NR** | no trace |
| 6.4.5.1\* | Corollary | **NR** | no trace |
| 6.4.10\* | Criterion | **NR** | `SEP` 2 files only |
| 6.5.1.1 | Theorem | **NR** | no trace |
| 6.6.2 | Proposition | **NR** | no trace |
| 6.7.2 | Lemma | **P** | `hyperspecial` 23 files (adjacent) |
| 6.8.1 | Lemma | **NR** | no trace |
| 6.8.2 | Criteria | **NR** | `compactification` 1 file |
| 6.8.3 | Corollary | **NR** | `compactFactor` 2 files |
| 6.8.5 | Fact | **NR** | no trace |

### 16.5 Corrections to §14's cited rows

- `3.2.3` (473 citations) was missing from §14's population entirely. Verdict
  unchanged and unchanged in severity: **DRIFT** — three non-equivalent
  fragments, none carrying the group action, its continuity, generic
  equivariance, or the smooth finite-type quotient presentation.
- `3.2.13` and `3.4.4` were marked unverified in §14 and remain unverified here;
  they are cited in docstrings of `ICMBaseChangeNormalization` and
  `IntegralCanonicalModelGeometry` respectively.
- `5.8.1` and `5.8.3` were listed as uncited in §14. They are **represented
  without citation**, as abstract `Prop` fields of `GoodEmbeddingBoundary`
  (`IsGoodEmbeddingWithRespectTo`, `IsReductiveZariskiClosureWithRespectTo`),
  with `IsGoodLatticeWithRespectTo` combining one real condition (perfect form)
  with the external half. Honest labeling on the project's part; a census
  omission on mine.

### 16.6 Net coverage of `Va3_2003.tex`

| Status | Count |
|---|---|
| Substantially represented and proved | **1** (3.2.3.3 and its base-change/descent theory) |
| Conditional reduction, hypothesis undischarged | 1 (3.4.1) |
| Represented as a named external boundary | 5 (2.3, 5.8.1, 5.8.3, 3.2.2.1, 3.2.2.3) |
| Represented but drifted | 3 (2.4, 3.2.3, 6.2.3) |
| Assumed as a hypothesis field | 1 (6.1.2\*) |
| Adjacent material only | 8 |
| Docstring quotation, no predicate | 3 (2.11, 3.4.5.1, and 3.4.4) |
| **No representation of any kind** | **43 named results, plus 184 unnamed numbered blocks** |
