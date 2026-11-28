# Source check, stage 1: statement index (Va3, ST, streamlined)

- **Sources.** `Va3_src/Va3_2003.tex` (Vasiu, *Integral canonical models of Shimura varieties of preabelian type*, arXiv math/0307098v1, the corrected version, cited in the repo as [Va3]); `GST_src/ST.tex` (Vasiu, *Generalized Serre–Tate ordinary theory*, arXiv math/0208216v4, cited as GST / [ST]); `Vasiu_integral_models_streamlined.tex` (a streamlined account; its dictionary is at lines 1170–1195); `arXiv-0811.2970v2.gz` (the 2008 survey *Three methods…*, read only as data and used only as a cross-reference for Va3 §5).
- **Repo commit.** `e0ef1774e7dc2e6395665ce866fd7c78efc0936a` (branch `claude/amazing-pasteur-3gi1or`), clean working tree.
- **Date.** 2026-11-28.
- **Method.** A script listed every `\Proclaim{…}` in Va3 (main text, lines 360–5413) and every bold `{\bf N.N(.N).}` paragraph or `\centerline` section in ST (lines 325–3437). It recorded line ranges, a TeX-stripped opening snippet, and the internal and external citations found in each item's text. I then added sub-rows for the numbered clauses that matter for the integral-model theory: Va3 3.2.1 1)–13), 3.2.2 1)–6), 3.2.2 4) A)–C), 3.2.3 1)–6), 3.2.3.1 0)–7), 3.2.3.2 a)–b), 3.2.7 1)–12), 4.3.5, 5.1.3–5.1.7, 5.2.6–5.2.12, 5.3.5–5.3.12, and 6.2.2 A)–G). To get the Lean status I grepped `RequestProject/` for source tags (`Va3 …`, `[Va3, …]`, `GST …`, streamlined `\label`s). I read the ledgers named in the task and, for every status other than ABSENT, opened the cited declaration to check whether it is a theorem, a structure field, or a `Prop`-valued input. Nothing was built and no Lean was run. No `sorry`/`axiom` occurs in `RequestProject/` code (grep), but `#print axioms` was **not** re-run.
- **Caveats.**
  1. Paraphrases marked `≈` are automatic: the item's title plus its opening words with TeX stripped. Only the rows on the M1 and Target-M paths have hand-written paraphrases.
  2. The "cites" column is regex-extracted and approximate. It mixes statement numbers with equation numbers and the occasional page number. External citations are given as bracket labels (e.g. `Fa4`, `Mi4, 4.11`).
  3. **Bibliography labels are not stable.** Inside `Va3_2003.tex`, the label `[Va3]` denotes a *sequel* (for example, "A complete proof of 6.1.2 will be presented in [Va3]"), and `[Va2]` is essentially the GST monograph. In ST and in the repo, `[Va3]` means `Va3_2003.tex` itself.
  4. Ids follow the source's own numbering. Unnumbered `\Proclaim`s such as Steps, Facts, Claims, or a "Proposition" inside a numbered paragraph inherit their parent's number (e.g. `3.2.3.2 Proposition`, `3.2.17 Step B`). Starred results (`*`) are those Va3 proves fully only in the abelian case or for large p (Va3 6.1.2.1).
  5. "Lean status" is deliberately conservative. A docstring citation does not count as a proof. A theorem whose content is a projection of a supplied field, or modus ponens on bare `Prop`s, counts as HYPOTHESIS.

## Status legend

| status | meaning |
|---|---|
| PROVED | A Lean theorem proves the statement, or the stated faithful special case, from standard axioms. |
| PROVED? | A Lean theorem proves a special case (GL2/rank two), the local or algebraic core, or the statement *relative to an explicit boundary hypothesis*. The note says which. |
| DEFINED / DEFINED? | A definition has a faithful (resp. partial or special-case) Lean counterpart. |
| HYPOTHESIS / HYPOTHESIS? | The statement appears in Lean only as a structure field, a `Prop` parameter, or caller-supplied data. `?` means the match is loose. |
| KNOWN-ISSUE | The repo's documentation already flags the statement as false, or the Lean package built around it as resting on a false clause. |
| ABSENT | Not in Lean. |
| `-` | Expository or setup paragraph, question, problem, expectation, or announcement, with no claim to formalize. |

## Counts by status (one row per statement or sub-row)

| status | Va3 | ST | total |
|---|---|---|---|
| PROVED | 1 | 0 | 1 |
| PROVED? | 15 | 0 | 15 |
| DEFINED | 8 | 0 | 8 |
| DEFINED? | 3 | 0 | 3 |
| HYPOTHESIS | 19 | 5 | 24 |
| HYPOTHESIS? | 7 | 1 | 8 |
| KNOWN-ISSUE | 4 | 1 | 5 |
| ABSENT | 280 | 260 | 540 |
| ABSENT? | 1 | 0 | 1 |
| - | 74 | 53 | 127 |
| **all rows** | 412 | 320 | 732 |

Of the 412 Va3 rows, 74 are `-`; of the 320 ST rows, 53 are `-`. Many ST rows marked ABSENT are setup paragraphs ("Notations", "Basic notations", …) that have a bold number.

## Notable findings (for the coordinator)

1. **Only one source clause is PROVED outright:** Va3 3.2.3.1 5). Even there only the normalization half is proved (`hasExtensionProperty_normalization_of_isGenericallyNormal`), and only for test classes that are *generically normal*. That property is proved for `smoothTestClass` and **not** for the source-faithful `healthyRegularTestClass`. So GST 8.2.3's last step ("N₁ has the EP, cf. [Va3, Rm. 3.2.3.1 5)]") is available in Lean only for the smooth test class.
2. **Va3 3.2.4 (uniqueness)** is a real theorem, `icm_uniquely_isomorphic`, but it is stated for the legacy single-object predicate `IsIntegralCanonicalModel` (Mathlib `Smooth` + EP). The repo's own guards show that no real object satisfies that predicate: full models are not locally of finite presentation (`FullPrimeToPFinitePresentation.not_smooth_model`), and finite modular levels fail EP (`not_hasExtensionProperty_modularIntegralLevelThreeModel`). No uniqueness theorem exists for `IsFullPrimeToPCanonicalModel`. The source's own route, via the SEP (3.2.3.1 7)), is absent.
3. **GST 8.2.1 and 8.2.2 are recorded in `SOURCE_LEDGER.md` as "assembly Verified".** In Lean, `torusSpecialPoint_lifts_over_BF` returns the supplied field `reciprocity_unramified_lift`, and `GSTCanonicalLiftReductionsDense.of_GST82` is monotonicity from the supplied field `ordinaryLocusDense`. They are classified HYPOTHESIS here. For 8.2.3, `gst_corollary_8_2_3` is bare-`Prop` modus ponens; the repo already flags this (audit N03).
4. **GST 8.2.4 inherits a known defect.** Its corrected Lean form (`gst_8_2_4_preabelian_transfer_sourceFaithful`) consumes the Va3 6.2.3 transfer. The Lean source package for 6.2.3 (`Va3Lemma623SourceData`) still has field `T : Va3CompactQuotientExtensionPropertyDescent`, which encodes the false descent half of Va3 3.2.3.1 6).
5. **Source items on the GST 8.2.3/8.2.4 path that are entirely ABSENT:** Va3 3.1.3 (reductive/torus extension over Z_(p), used in 8.2.2); 6.2.3.1 (2^m-torsion Galois covers of components, used in 8.2.3); 3.2.7 10) (covers with prescribed G^der, used in 8.2.4); the proof of 3.4.1 (finite-type quotients, used in 8.2.3); 6.2.2 (going down); and ST 1.6.1 and 1.6.3(a), whose proofs occupy ST §§3–6.
6. **Faltings' purity theorem (Va3 3.2.2 1), proved in 3.2.17) is only an input** (`FaltingsHealthyTheorem`, the field `healthy_of_smooth`). The repo notes that 3.2.17 Step B is corrected in Vasiu, Michigan Math. J. 52 (2004), and the streamlined file uses that corrected theorem.
7. **For G = GL2 the source has a shorter route.** The modular curve is the genus-1 Siegel case, Va3 3.2.9, whose ICM is Mumford's moduli scheme plus the EP of [Mi4, pp. 170–171]. The open Lean hypothesis `ModularLevelwiseExtension` (good reduction at full prime-to-p level over healthy regular tests) is exactly that EP content. Va3 6.2.3 and GST 8.2.3–8.2.4 are needed only to transfer to other data with the same adjoint group. See SPINE.md.
8. **Va3 4.2.2, 4.3.4–4.3.6, 5.8.1 and 5.8.6 are proved only in the rank-two GL2 case.** The well-positioned condition is checked there with the *empty* tensor family. Lie recovery (Va3 4.2.2 / streamlined `prop:lie-recovery`) is proved only as the forward inclusion.

## Streamlined file (`Vasiu_integral_models_streamlined.tex`): labelled items mapped to source numbering

| streamlined item | line | source numbering | Lean status | Lean / note |
|---|---|---|---|---|
| Theorem (Hodge type) thm:hodge-main | 177 | Va3 5.1 | HYPOTHESIS | Main.hodge_main (Prop assembly) |
| Theorem (Practical large-prime form) | 196 | Va3 5.7.1, 5.8.6 | PROVED? | standardRankTwoCorollary586 (GL2 only) |
| Theorem (abelian type) thm:abelian-main | 218 | Va3 6.4.1 (abelian case), 6.2.2, 6.4.2 | HYPOTHESIS | Main.abelian_main (Prop assembly) |
| Theorem (Preabelian type; status of 2003 source) | 227 | Va3 6.4.1*, 6.1.2*, 6.8.6; GST 8.2.4 | HYPOTHESIS | TargetMSourceFaithfulInput |
| Definition (Types) | 285 | Va3 2.5 | ABSENT |  |
| Definition (Healthy regular scheme) | 299 | Va3 3.2.1 1)–2) | DEFINED | IsHealthyRegular (HealthyRegularScheme.lean) |
| Definition (Extension property) | 306 | Va3 3.2.3 3) | DEFINED | HasExtensionProperty |
| Definition (ICM) def:icm | 312 | Va3 3.2.3 6) | DEFINED | IsFullPrimeToPCanonicalModel |
| Proposition (Uniqueness) prop:uniqueness | 326 | Va3 3.2.4 | PROVED? | icm_uniquely_isomorphic (legacy predicate) |
| Proposition prop:normalization-criterion | 340 | Va3 3.4.1, 3.4.4 | PROVED? | isIntegralCanonicalModel_of_isNormalizationOfIn; Framework.normalization_is_icm |
| Theorem (Purity for abelian schemes; input) | 360 | Va3 3.2.2 1), 3.2.17; Vasiu 2004 | HYPOTHESIS | FaltingsHealthyTheorem — source labels it an input |
| Lemma (Base change and pro-étale invariance) | 380 | Va3 3.2.2.1, 3.2.3.3, 3.2.3.1 6) | KNOWN-ISSUE | HealthyRegularBaseChangeTheorem; hasExtensionProperty_of_levelwise — check that the streamlined pro-étale invariance is only the valid ascent |
| Definition def:admissible-tensors | 406 | Va3 4.3.4–4.3.5 | DEFINED? | Conditional/DerivedAdmissibleTensorInvariance.lean |
| Proposition (Lie recovery) prop:lie-recovery | 454 | Va3 4.2.2, 4.3.10 | PROVED? | targetLie_le_degreeFourTensorStabilizer_of_perfectForms (forward inclusion only) |
| Lemma (Toric tensors) | 502 | Va3 4.3.13–4.3.14 | ABSENT |  |
| Corollary (Admissible tensors for Hodge data) | 520 | Va3 4.3.10 b), 5.7.1 | ABSENT |  |
| Proposition (Output of the bridge) prop:bridge-output | 653 | Va3 5.2–5.3 | ABSENT | Crystalline/* infrastructure only |
| Lemma (Tangent map) lem:tangent | 723 | Va3 5.4.7–5.4.8 | HYPOTHESIS | TangentMapIso (Bridge.lean); Hodge*Comparison structures |
| Proposition (Completed local ring) prop:completed-local | 742 | Va3 5.4.8, 5.5 | HYPOTHESIS | CompletedLocalSmoothnessCriterionPackage etc. |
| Lemma (Free quotient) lem:free-quotient | 780 | Va3 3.4.5.1, 6.2.2 | PROVED? | etale_fixedPoints_of_tame (Verified/TameInvariantEtale.lean) — affine tame-invariant core |
| Proposition (Downward descent) prop:downward-descent | 817 | Va3 6.2.2 | HYPOTHESIS | Descent.downward_descent (Prop assembly) |
| Definition (Relative PEL embedding) | 866 | Va3 4.3.16, 6.6.5.2 | ABSENT |  |
| Proposition (Good Hodge cover; input) | 877 | Va3 6.4.2, 6.5.1.1, 6.6 | HYPOTHESIS | Descent.GoodHodgeCover |
| Definition (Component lifting) | 941 | Va3 6.8.1 hypothesis | HYPOTHESIS | CanonicalWittLiftGeometry / hCL_generic |
| Proposition (Tame going-up) prop:tame-going-up | 948 | Va3 6.1, 6.8.1–6.8.2 | PROVED? | local Kummer core proved; Main.preabelian_conditional (Prop) |
| Proposition (Proper case; input) | 992 | Va3 6.8.2 a), 6.8.3 | ABSENT |  |
| Proposition (Large-prime case; input) | 1007 | Va3 6.8.5 | ABSENT |  |
| Proposition (Recognition criterion) | 1045 | Va3 6.4.10, 6.4.11 | ABSENT |  |

The survey arXiv:0811.2970 (882 lines) re-presents Va3 §5 as "Method I" (§4.1–4.9: Faltings Cor. 9, then Steps 1–5) and discusses Kisin's and de Jong's alternatives (Methods II–III). No Lean declaration cites it.

## Va3 (`Va3_src/Va3_2003.tex`)

| id | lines | kind | paraphrase | cites (internal; external) | Lean status | Lean / note | chunk |
|---|---|---|---|---|---|---|---|
| 1.0 | 373–396 | para | ≈ Let the pair (G,X) define an arbitrary Shimura variety (cf. 2.3) and let Sh(G,X) be the canonical model of thi… | 2.3, 2.6, 2.8, 3.2.7 2), 3.2.4, 3.2, 3.5, 3.2.3.2 ; De2, 2.7.1; La, p. 411; Mi4, p. 169; Mi3, footnote of p. 513; FC, p. 185 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.0 Proposition | 397–419 | prop | Formally étale henselian DVR ext. O→O1: Y healthy iff Y_O1 healthy; EP iff EP after base change | 3.2.2.3 A), 3.2.2.4 a), 1.2, 1.2.2 ; LR; Ko; Va2; Va5 | HYPOTHESIS | HealthyRegularBaseChangeTheorem (Conditional/ICMExtensionPropertyBaseChange.lean) — restates 3.2.2.1 (healthy part: hypothesis) and 3.2.3.3 2) (EP part: see that row) | VA3-1 |
| 1.1 | 420–422 | para | ≈ Our basic result (see 5.1) is: | 5.1 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.1 Theorem 0 | 423–432 | thm | Hodge type + condition (*) at p ⇒ normalization of the Siegel closure is an ICM (=5.1) | 5.1, 1.2.6 ; Fa1; Fa3 | ABSENT | restates 5.1 (Hodge type basic result); see 5.1 | VA3-1 |
| 1.2 | 433–440 | para | ≈ To explain 1.1, we start with an injective map f (G,X)↪ (G(W,ψ),S) (cf. 2.4). Here the pair (GSp(W,ψ),S) defin… | 1.1, 2.4, 2.5, 4.3.4, 4.1 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.2.1 | 441–445 | para | ≈ It is well known that the Z_(p)-scheme M parameterizing isomorphism classes of principally polarized abelian s… | 3.2.9 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.2.2 | 446–463 | para | ≈ The normalization N of the Zariski closure of Sh(G,X)/H in M_O_(v) is a normal integral model of Sh(G,X)/H hav… | 3.4.1, 3.2.3, 3.4.4, 5.2.12, 5.2.10, 5.3, 5.4, 5.2.1 ; Fa3, Cor. 9; Fa3, Th. 7; Fa1; Fa2; Fa3 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.2.3 | 464–468 | para | ≈ On the way of proving the formal smoothness of N we obtain (cf. 5.2.16) an improvement in the Principle B of [… | 5.2.16 ; Bl, 3.1 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.2.4 | 469–474 | para | ≈ Chapter 5 is entirely devoted to the construction of such local deformations and to the proof of the formal sm… | 4.3, 4.3.10 b), 4.3.10.1, 4.3.13, 3.1.6, 4.3.6 2), 3.1.2 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.2.5 | 475–478 | para | ≈ In 5.7.5 we illustrate our ideas in the case of classical Spin modular varieties of odd dimension (and rank tw… | 5.7.5, 4.3.1 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.2.6 | 479–494 | para | ≈ The condition (*) means: there is an injective map f (G,X)↪ (G(W,ψ),S) for which there is a Z_(p)-lattice L of… | 1.2, 5.8.7, 5.8.1, 4.3.2, 4.2.1, 4.3.10, 5.7.1 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.2.6 Fact | 495–500 | fact | ≈ The family of tensors formed by π((G^der),W), B and B^* is Z_(p)-well positioned for G^der. The role of ψ is i… |  | - | introduction: overview / restatement of later items | VA3-1 |
| 1.2.6.1 | 501–505 | para | ≈ The condition (*) is satisfied if there is a Z_(p)-lattice L of W such that ψ L_(p)⊗ L_(p)_(p) is perfect, the… | 5.7.1 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.2.6.2 | 506–510 | para | ≈ The use of tensors (Hodge cycles) of degree 4 allows us to have a uniform treatment of all Shimura varieties o… |  ; Va2; De2 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.3 | 511–514 | para | ≈ We prove (6.5.1.1) the Z_(p)-version of the main result of [De2]. In its simplified form (6.4.2): | 6.5.1.1, 6.4.2 ; De2 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.3 Theorem 1 | 515–519 | thm | Z_(p)-version of Deligne: adjoint abelian type, p ≥ 5 unramified ⇒ good Hodge-type cover (=6.4.2) | 5.1 | ABSENT | restates 6.4.2 | VA3-1 |
| 1.3.1 | 520–531 | para | ≈ There are three main tools needed for the proof of Theorem 1. The first two are provided by [De2, 2.3.10] and … | 1.2.6.1, 6.5, 6.6, 6.6.2, 5.7.4, 6.5.1.1, 4.3.16 ; De2, 2.3.10; De2 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.4 | 532–537 | para | ≈ Theorem 1 implies a positive answer to Milne's conjecture in the case of Shimura varieties of preabelian type … | 6.4.1 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.4 Theorem 2.* | 538–550 | thm | Preabelian type, p ≥ 5, G unramified ⇒ ICM exists (=6.4.1) | 6.1, 6.2, 6.2.2, 3.4.5.1, 6.2.2.1, 5.4.6, 1.2.2, 3.2.14 ; De1, 1.15; Va3; De2, 2.3.8 | HYPOTHESIS | see 6.4.1 — restates 6.4.1 (preabelian existence, p ≥ 5) | VA3-1 |
| 1.4.1 | 551–555 | para | ≈ For making some of the main results easily accessible to a larger mathematical community, we state in 6.4.10 a… | 6.4.10 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.5 | 556–559 | para | ≈ Different quotients of integral canonical models of a Shimura variety Sh(G,X) of preabelian type with respect … | 6.4.3, 6.4.4 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.5 Theorem 3.* | 560–567 | thm | Quotients by H_S over O_(S) for sets S of primes (=6.4.4) | 2.11, 6.4.6, 6.4.11, 6.2.4.1, 6.2.3, 6.2.2, 6.5, 6.6 | ABSENT | restates 6.4.4 | VA3-1 |
| 1.6 | 568–583 | para | ≈ We present now the part of [Va2] which brings more light to some parts of the present paper. All that follows … | 1.8, 1.2 ; Va2; Va1 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.6.1 | 584–589 | para | ≈ The point defined by the generic fibre of the G-canonical lift of a G-ordinary point of N_k(v) with values in … | 2.10, 5.6.5, 5.6.6, 5.8.8 ; Mi5, 0.1; Va2 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.6.2 | 590–599 | para | ≈ To any point y Spec(k)_k(v) (with k an algebraically closed field) we attach (see 5.4.6 for the case k=F) a Li… | 5.4.6 ; Fa1 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.7 | 600–605 | para | ≈ We also show how the results mentioned in 1.6.1, together with their proofs, can be used for handling the Lang… | 1.6.1 ; LR; Mi5; Pf | - | introduction: overview / restatement of later items | VA3-1 |
| 1.7.1 | 606–616 | para | ≈ The proof of [Mi5, 0.1] together with [Mi5, 6.4] imply (cf. also [Mi5, 6.12]; [Mi5, 6.12] is worked out under … | 5.6.4, 1.7 ; Mi5, 0.1; Mi5, 6.4; Mi5, 6.12; Mi5, p. 24; Mi5 | - | introduction: overview / restatement of later items | VA3-1 |
| 1.8 | 617–629 | para | ≈ In [Va3] we introduce the notion of an integral canonical model of a Kuga variety of Hodge type. Their existen… |  ; Va3; Mi4, 2.18; FC; Har | - | introduction: overview / restatement of later items | VA3-1 |
| 1.9 | 630–647 | para | ≈ A part of the results presented in this paper, is a completely revised and improved version of the first part … | 4.3.11, 6.3, 6.5.1.1, 6.6, 3.2, 4.1, 5.1, 5.6 ; Va1; Fa3; Fa4; Mi1; Mi6 | - | introduction: overview / restatement of later items | VA3-1 |
| 2.1 | 648–685 | notation | ≈ Reductive groups over fields are always assumed connected. Reductive group schemes are understood to have conn… | 2.3, 2.8, 3.2.6, 4.3.3, 5.7.2, 6.6.1 ; De2, 2.7.1; SGA1, p. 275; Hart; De3; N | - | notations and conventions | VA3-1 |
| 2.2 | 686–699 | para | ≈ Let be _C/RG_m. We have: (R)=C^* and (C)=C^*×C^*. The last identification is made in such a way that the inclu… |  | - | the Deligne torus S | VA3-1 |
| 2.3 | 700–772 | def | Def. Shimura pair (G,X) with axioms SV1–SV3; Sh_H(G,X)(C)=G(Q)\X×G(A_f)/H |  ; De2, 1.1.14; De2, 1.1.17; BB; De2, 2.1 | HYPOTHESIS | ShimuraDatumBoundary (Conditional/CorrectedHodgeCoverSourceData.lean) — abstract signature; GL2 datum built concretely in Vasiu/ModularCurve* | VA3-1 |
| 2.4 | 773–790 | def | Def. maps, injective maps, finite maps, covers of Shimura pairs |  ; BB | HYPOTHESIS | ShimuraDatumBoundary maps; CorrectedPreabelianTransferData — abstract; finite maps/covers are data | VA3-1 |
| 2.4.0 | 791–813 | para | ≈ The category Sh whose objects are Shimura varieties and whose morphisms are morphisms between them has finite … | 2.5.1 ; Mi4, 4.11 | ABSENT |  | VA3-1 |
| 2.4.1 | 814–817 | step | ≈ Let (G,X) define an arbitrary Shimura variety. Then Sh(G^ad,X^ad) (X^ad being the G^ad(R)-conjugacy class of h… |  | ABSENT |  | VA3-1 |
| 2.4.2 | 818–821 | para | ≈ An injective map (T,h)↪ (G,X) with T a torus is called a special pair in (G,X). |  | PROVED? | Vasiu/ModularCurveSpecialPoints.lean, ModularCurveCM* (GL2 standard CM special pair) — GL2 / Q(i) special case only (PROJECT_STATUS) | VA3-1 |
| 2.4.3 | 822–825 | para | ≈ The group Aut(Sh(G,X)) (of automorphisms of the Shimura variety Sh(G,X)) is the subgroup of Aut(G)(Q) (it is o… |  ; De2, 1.2.8 (ii) | ABSENT |  | VA3-1 |
| 2.5 | 826–828 | example | ≈  |  | - |  | VA3-1 |
| 2.5 Example 1 | 829–836 | example | ≈ Let T be a torus over Q. For any homomorphism h→ T_R, the pair (T,h) satisfies the axioms SV1 to SV3, and so d… |  | ABSENT |  | VA3-1 |
| 2.5 Example 2 | 837–850 | example | ≈ Let (W,ψ) be a symplectic space over Q. Let GSp:=G,Sp(W,ψ) be the group of its symplectic similitudes. The Sie… |  | ABSENT | Siegel datum; GL2 = GSp2 used concretely | VA3-1 |
| 2.5 Definition 1 | 851–877 | def | ≈ A Shimura variety Sh(G,X) is said to be of Hodge type if there is an injective map from it into a Siegel modul… |  ; De2, 2.1.1; De2, 2.3.2 | HYPOTHESIS? | GoodEmbeddingBoundary (Conditional/CorrectedHodgeCoverSourceData.lean) — abstract; GL2→GSp(W,ψ) rank-two embedding concrete | VA3-1 |
| 2.5 Example 3 | 878–887 | example | ≈ The product of two Shimura varieties Sh(G_1,X_1) and Sh(G_2,X_2) of Hodge type is not of Hodge type. But the S… | 2.4.0, 2.5.1 | ABSENT |  | VA3-1 |
| 2.5 Definitions 2 | 888–891 | def | ≈ A Shimura variety defined by a pair (G,X) with G an adjoint group is said to be an adjoint Shimura variety or … |  ; De2 | ABSENT |  | VA3-1 |
| 2.5 Definitions 3 | 892–899 | def | ≈ A Shimura variety Sh(G,X) is called of preabelian type if there is a Shimura variety Sh(G_1,X_1) of Hodge type… |  ; De2, 2.3.8 | ABSENT | preabelian type: not defined in Lean | VA3-1 |
| 2.5 Example 4 | 900–903 | example | ≈ A Shimura variety of dimension 1 is called a Shimura curve and a Shimura variety of dimension 2 is called a Sh… |  | - |  | VA3-1 |
| 2.5 Definition 4 | 904–909 | def | ≈ A Shimura pair (G,X) (resp. variety Sh(G,X)) is said to be of compact type if Sh(G,X) is a pro-étale cover of … |  ; BHC | ABSENT |  | VA3-1 |
| 2.5 Example 5 | 910–913 | example | ≈ (G,X) is of compact type if G^ad is a simple Q--group such that G^ad_R has compact factors. |  | ABSENT |  | VA3-1 |
| 2.5.1 | 914–922 | example | ≈ Let (G,X) be such that the semisimple group G^der is simply connected, G^=G_m, and X has precisely two connect… | 5.7.5 ; De1, 0.4 | ABSENT |  | VA3-1 |
| 2.6 | 923–940 | para | Def. reflex field E(G,X) (field of definition of the conjugacy class of μ_h) |  | HYPOTHESIS? | S.reflexField (ShimuraDatumBoundary) — abstract field; GL2 CM coefficient field Q(i) proved concretely | VA3-1 |
| 2.7 | 941–966 | para | Reciprocity map for a 0-dimensional pair (T,{h}): r = N_{E/Q}∘μ_h, Galois action on Sh(T,{h}) | 2.5 | PROVED? | Vasiu/ModularCurveCMReflexNorm*.lean, ModularCurveCMReciprocity.lean — only reflex-norm formula for the standard Q(i) CM torus; Artin reciprocity open (PROJECT_STATUS) | VA3-1 |
| 2.8 | 967–995 | para | Def./existence of the canonical model Sh(G,X) over E(G,X) (Deligne, Milne) |  ; De1; De2; Mi2 | HYPOTHESIS | TargetMSourceFaithfulInput.genericIso / genericAction (Vasiu/TargetMSourceFaithful.lean) — canonical model over E(G,X) is never constructed; generic identification is an input | VA3-1 |
| 2.9 | 996–1006 | para | Maps (G,X)→(G1,X1) give E(G1,X1) ⊂ E(G,X) and functorial morphisms of canonical models [De1 5.4] |  ; De1, 5.4 | HYPOTHESIS? | Conditional/VasiuProEtaleCover.lean, Concrete/FiniteEtaleTower.lean — functorial maps/pro-finiteness used as tower data | VA3-1 |
| 2.10 | 1007–1011 | def | ≈ Let Sh(G,X) be an arbitrary Shimura variety and let H be a compact subgroup of G(A_f). A point w of Sh_H(G,X) … |  | ABSENT | GL2 CM points exist concretely; no general definition | VA3-1 |
| 2.11 | 1012–1027 | def | Def. H smooth for (G,X) (free action); S-smooth, p-smooth, S-smooth | 3.2.8 ; De2, 2.1.1; De2, p. 266--267 | HYPOTHESIS? | HeckeActionScope / FiniteEtaleTower (free actions as data) — smoothness of H encoded only via smooth tower hypotheses | VA3-1 |
| 2.11.1 | 1028–1034 | para | ≈ For any reductive group ~ G over Q we denote by (~ G) the set of primes l such that ~ G is unramified over Q_l… |  | ABSENT |  | VA3-1 |
| 2.12 | 1035–1065 | remark | ≈ For any Shimura pair (G,X) there are finite maps f (G_1,X_1)→ (G,X) and f_1 (G_1,X_1)→ (G_2,X_2) such that: --… | 2.4.0, 4.1, 3.1, 3.2, 3.3, 3.5 ; De2, 2.3.12; De3 | ABSENT |  | VA3-1 |
| 3.1 | 1066–1076 | para | ≈ We restrict ourselves to what we need. Let V be a complete DVR with a perfect residue field k and let K be its… |  ; Ti, 3.2; Ti, 2.1 and 2.2; Ti, 1.10.2 and 2.4; Ti, 3.8.1; Ti, 1.10.2 | - |  | VA3-1 |
| 3.1.1 | 1077–1084 | remark | ≈ Let G_K↪ G_1_K be an inclusion of reductive groups over K with G_K^der=G_1_K^der. We assume that G_1_K is unra… | 4.3.9 | ABSENT |  | VA3-1 |
| 3.1.2 | 1085–1090 | para | ≈ We digress a little bit on this subject as it is not covered in [Ti] or [Ja]. In this section we consider only… |  ; Ti; Ja | - |  | VA3-1 |
| 3.1.2.1 | 1091–1153 | prop | Extension of homomorphisms of smooth affine groups over V; hyperspecial subgroups and closures | 4.3.10 b) ; Bo, p. 218; BLR, Prop. 2, p. 64; BLR, Prop. 1, p. 63; BLR, section 3.3; BLR, Prop. 3, p. 66 | ABSENT |  | VA3-1 |
| 3.1.2.2 | 1154–1163 | remark | ≈ 1) Let G_1_K and G_2_K be two reductive groups over K such that G_1_K is a subgroup of G_2_K and such that the… | 3.1.2.1 d), 3.1.2.1 c) ; Ja, 10.4; Ti, 3.4 | ABSENT |  | VA3-1 |
| 3.1.3 | 1164–1177 | lemma | Every reductive G/Q unramified at p extends to a reductive group over Z_(p) |  | ABSENT | used by GST 8.2.2 (torus T1 extends over Z_(p)) | VA3-1 |
| 3.1.3.1 | 1178–1185 | claim | Claim: descent of schemes of finite type from O^sh to an étale DVR extension (BLR approximation) |  ; BLR, 6.7 | ABSENT |  | VA3-1 |
| 3.1.3.1 Step -1 | 1186–1193 | step | ≈ We can assume that the special fibre Y_S of Y is non-empty. It is well known that the Claim is true if Y is af… |  | ABSENT |  | VA3-1 |
| 3.1.3.1 Step 0 | 1194–1199 | step | ≈ We can work around a point y as above. In particular we can assume that Y_S is affine, and so separated. Furth… |  ; BLR, 6.5 | ABSENT |  | VA3-1 |
| 3.1.3.1 Step 1 | 1200–1204 | step | ≈ We can assume that Y_L and Y are normal schemes (as O is an excellent ring, the argument is the same as the on… |  | ABSENT |  | VA3-1 |
| 3.1.3.1 Step 2 | 1205–1233 | step | ≈ A. From now on we assume that O is a henselian ring. B. Even better, we can assume that O is a strictly hensel… |  ; BLR, 6.2 | ABSENT |  | VA3-1 |
| 3.1.3.1 Step 3 | 1234–1240 | step | ≈ We can assume that there is a scheme U over O such that its generic fibre is Y_L and its extension to O is an … |  ; BLR, 6, p. 161 | ABSENT |  | VA3-1 |
| 3.1.3.1 Step 4 | 1241–1245 | step | ≈ From the Artin's approximation theorem (this is standard --see [BLR, Th. 12, p. 83]--: O is an excellent ring,… |  ; BLR, Th. 12, p. 83 | ABSENT |  | VA3-1 |
| 3.1.3.1 Step 5 | 1246–1255 | step | ≈ Morally Y^_O should be Y. The failure of being so might happen if the topology on the underlying set of Y^_O i… |  ; Na; Vo | ABSENT |  | VA3-1 |
| 3.1.3.1 Step 6 | 1256–1263 | step | ≈ To end the proof we are left with the proof of the existence of Y_3 for a suitable choice of Y_3. A well known… |  ; Vo, 2.5; Hart, 7.17.3, p. 169 | ABSENT |  | VA3-1 |
| 3.1.3.1.1 | 1264–1271 | remark | ≈ 1) We preferred to include the above proof of 3.1.3 (it also works when Z_(p) is replaced by an arbitrary DVR … | 3.1.3, 3.1.3.1 ; Ma, Cor. 2 of p. 234 and 31.H | ABSENT |  | VA3-1 |
| 3.1.3.2 | 1272–1277 | remark | ≈ Let now O be an arbitrary DVR having a perfect residue field. Let G_L be a reductive group over the field L of… | 3.1.3.1, 3.1.2.1 a) | ABSENT |  | VA3-1 |
| 3.1.4 | 1278–1287 | remark | ≈ Let (G,X)↪ (G_1,X_1) be an injective map of Shimura pairs and let p be a rational prime. If G^der and the conn… |  ; Ha, 5.5.3; Ti, 1.10 | ABSENT |  | VA3-1 |
| 3.1.5 | 1288–1290 | remark | ≈ Let G_K=G_1K× G_2K be a product of reductive groups over K. Then G_K is unramified over K iff G_1K and G_2K ar… |  | ABSENT |  | VA3-1 |
| 3.1.6 | 1291–1302 | lemma | Lemma: Zariski closures of reductive groups in GL(M) over faithfully flat Z_(p)-domains | 3.1.2.1 c), 3.1.2.2 3) | ABSENT |  | VA3-1 |
| 3.1.6.1 | 1303–1307 | remark | ≈ The above Lemma remains true if Z_(p) is replaced by an arbitrary DVR. Even more generally, it remains true if… | 3.1.2.2 3) | ABSENT |  | VA3-1 |
| 3.2 | 1308–1313 | remark | ≈ In 3.2.1 and 3.2.2 we introduce the general theory of healthy normal schemes. The need of such a theory was fe… | 3.2.1, 3.2.2, 6.8, 3.2.3, 3.2.16, 3.2.7 6), 3.2.3.2.1, 3.2.17 ; FC, p. 185; Fa4 | - | overview of 3.2 | VA3-2 |
| 3.2.1 | 1314–1361 | def | ≈ 1) A pair (Y,U), with Y a flat scheme over Spec(Z) and with U an open subscheme of Y containing the generic fi… |  | DEFINED | see sub-rows — only 1) and 2) are defined | VA3-2 |
| 3.2.1 1) | 1315–1321 | def | Def. extensible pair (Y,U): U ⊇ Y_Q open, complement of codim ≥2; quasi-extensible pairs |  | DEFINED | IsExtensibleOpen (Conditional/HealthyRegularScheme.lean); IsExtensiblePair (Conditional/ExtensiblePairExtension.lean) — over Spec O instead of Spec Z; Y_Q encoded as generic fibre; quasi-extensible pairs absent | VA3-2 |
| 3.2.1 2) | 1322–1323 | def | Def. healthy normal scheme: abelian schemes over U extend over Y for every extensible pair |  | DEFINED | IsHealthy, IsHealthyRegular (Conditional/HealthyRegularScheme.lean) — uses AbelianSchemeCore; not used by any production carrier (PROJECT_STATUS) | VA3-2 |
| 3.2.1 3) | 1324–1325 | def | Def. quasi healthy (extension after a finite étale normalization) |  | ABSENT |  | VA3-2 |
| 3.2.1 4) | 1326–1327 | def | Def. almost healthy (abelian schemes on Y_Q with all l^N-level structures extend) |  | ABSENT |  | VA3-2 |
| 3.2.1 5) | 1328–1329 | def | Def. n healthy (abelian schemes of dim ≤ n) |  | ABSENT |  | VA3-2 |
| 3.2.1 6) | 1330–1332 | def | Def. locally healthy |  | ABSENT |  | VA3-2 |
| 3.2.1 7) | 1333–1335 | def | Def. variants (n quasi / n almost / locally ...) |  | ABSENT |  | VA3-2 |
| 3.2.1 8) | 1336–1346 | def | Def. very healthy regular scheme over Dedekind D ⊇ Z[1/2] (closed-point and completed-ring conditions) |  | ABSENT |  | VA3-2 |
| 3.2.1 9) | 1347–1348 | def | Def. p-healthy (p-divisible groups extend uniquely) |  | ABSENT |  | VA3-2 |
| 3.2.1 10) | 1349–1350 | def | Def. p-f-healthy (finite flat p-power group schemes extend uniquely) |  | ABSENT |  | VA3-2 |
| 3.2.1 11) | 1351–1352 | def | Def. strongly p-healthy |  | ABSENT |  | VA3-2 |
| 3.2.1 12) | 1353–1355 | def | Def. strongly p-f-healthy |  | ABSENT |  | VA3-2 |
| 3.2.1 13) | 1356–1361 | def | Def. local variants of 9)-12) |  | ABSENT |  | VA3-2 |
| 3.2.1.1 | 1362–1409 | remark | ≈ 1) If D is a DVR faithfully flat over Z_(p), in order that there are very healthy regular schemes over D with … | 3.2.1 8), 3.2.1 4), 3.2.17, 3.2.1, 3.2.2 1), 3.2.2 5), 3.2.2.2, 3.2.2 4) ; Ra, 3.3.3; FC, 6.2, p. 181; BLR, Cor. 2, p. 177; FC, 4.11, p. 23 | ABSENT | 16 remarks (Raynaud, NOS, quotients, limits); none formalized | VA3-2 |
| 3.2.1.2 | 1410–1417 | question | ≈ 1) Is it true that any local healthy regular scheme over Z_(p), of dimension at least 2, is p-healthy? 2) Is t… | 3.2.2.3 B) | - | open questions | VA3-2 |
| 3.2.1.3 | 1418–1420 | problem | ≈ Characterize the healthy regular schemes independently of the use of abelian schemes or of p-divisible groups. |  | - | problem | VA3-2 |
| 3.2.1.4 | 1421–1435 | expect | ≈ 1) If Y is a local healthy normal scheme, then we do expect that its (strict) henselization is also a healthy … | 3.2.2, 3.2.1, 3.2.1 9), 3.2.2 5) ; T; Va2 | - | expectations | VA3-2 |
| 3.2.2 | 1436–1487 | remark | ≈ 1) According to [Fa4], if e<p-1, then any regular formally smooth scheme over O is a healthy regular scheme. A… | 3.2.17, 3.2.1 8), 3.2.1 ; Fa4 | HYPOTHESIS | see sub-rows | VA3-2 |
| 3.2.2 1) | 1437–1438 | remark | Faltings [Fa4]: e<p-1 ⇒ regular formally smooth O-schemes are healthy; very healthy ⇒ healthy (and p-healthy) | 3.2.17 ; Fa4 | HYPOTHESIS | FaltingsHealthyTheorem, SmoothRegularityTheorem (Conditional/HealthyRegularScheme.lean); HealthyRegularTestClass.healthy_of_smooth field — Faltings purity (Prop input); proof = 3.2.17, whose Step B is KNOWN-ISSUE | VA3-2 |
| 3.2.2 2) | 1439–1441 | remark | healthy regular ⇒ almost healthy; integral almost healthy regular with trivial π1 ⇒ healthy (purity) |  | ABSENT |  | VA3-2 |
| 3.2.2 3) | 1442–1446 | remark | abstract very healthy regular ⇒ healthy (and p-healthy over Z_(p)); stability of the class | 3.2.1 8), 3.2.17 | ABSENT |  | VA3-2 |
| 3.2.2 4) | 1447–1449 | remark | Étale q:Y1→Y which is an étale cover over an extensible U: A) healthy ascends; B) iff for étale covers; C) iff for pro-étale covers |  | HYPOTHESIS | Va3ExtensiblePairDescent (Conditional/ExtensiblePairExtension.lean) — stability of the test class under (pro-)étale covers is an input | VA3-2 |
| 3.2.2 4) A) | 1450–1461 | remark | If Y healthy normal then Y1 healthy normal (proof via Weil restriction / descent) |  | HYPOTHESIS? | Va3ExtensiblePairDescent (Conditional/ExtensiblePairExtension.lean) | VA3-2 |
| 3.2.2 4) B) | 1462–1470 | remark | For an étale cover q: Y1 healthy iff Y healthy | 3.2.1 | ABSENT |  | VA3-2 |
| 3.2.2 4) C) | 1471–1478 | remark | For a pro-étale cover q: Y1 healthy iff Y healthy | 3.2.1 | HYPOTHESIS? | (implicitly in Va3ExtensiblePairDescent) — used by Va3 3.2.3.1 6) and 6.2.2 B) | VA3-2 |
| 3.2.2 5) | 1479–1485 | remark | Examples: plenty of healthy regular schemes that are not very healthy | 3.2.17 | ABSENT |  | VA3-2 |
| 3.2.2 6) | 1486–1487 | remark | Non-acceptable definition warning; leads to tentative S-healthy definition |  | - |  | VA3-2 |
| 3.2.2 Definition (tentative) | 1488–1494 | def | ≈ We call a regular O-scheme S-healthy (the letter S stands for the word strongly) if the completion of the hens… | 3.2.17, 3.2.2.3.1 | ABSENT |  | VA3-2 |
| 3.2.2.1 | 1495–1518 | prop | O henselian DVR, O→O1 formally étale: Y regular is healthy iff Y_O1 is healthy | 3.2.2 4), 3.2.17, 3.2.1.1 16) ; BLR, Th. 12, p. 83; SGA1, p. 253; Mu; FC, 2.7 of p. 9; Ha, ex. 2.4, p. 79 | HYPOTHESIS | HealthyRegularBaseChangeTheorem.ascend/restrict; StrictHenselizationBaseChangeBoundary (Conditional/ICMExtensionPropertyBaseChange.lean) — proved only for smoothTestClass along smooth base maps (healthyRegularBaseChange_smooth) | VA3-2 |
| 3.2.2.2 | 1519–1539 | lemma | Local henselian healthy R (dim ≥2): limits of smooth R-schemes with dominant transitions are healthy | 3.2.2 4), 3.2.2 2), 3.2.1.1 15), 3.2.17, 3.2.2.1 | ABSENT |  | VA3-2 |
| 3.2.2.3 | 1540–1569 | cor | A) Y_Z healthy for pro-étale limits Z of smooth schemes; Y_O1 healthy for ramification-1 O→O1; B) completions | 3.2.2.2, 3.2.2 4), 3.2.2.1 | HYPOTHESIS | HealthyRegularBaseChangeTheorem (Conditional/ICMExtensionPropertyBaseChange.lean) — A) 2) and B) only as base-change inputs | VA3-2 |
| 3.2.2.3.1 | 1570–1573 | def | ≈ A healthy regular scheme over Z_(p) is called R-healthy (R stands to honor the theorem of Raynaud mentioned in… | 3.2.1.1 2) | ABSENT |  | VA3-2 |
| 3.2.2.4 | 1574–1592 | remark | ≈ a) Part 2) of 3.2.2.3 A) is in essence the maximum it can be said in full generality for the case of a ring ho… | 3.2.2.3 A), 3.2.2.3, 3.2.2.3.1, 3.2.2 1), 3.2.2 5), 3.2.5 ; Mi4, Ch. 2; Mi3, p. 513; Mi4, 2.7 | ABSENT |  | VA3-2 |
| 3.2.3 | 1593–1631 | def | ≈ 1) An integral model of Sh_H(G,X) over O is a faithfully flat scheme M over O together with a G(A_f^p)-continu… | 2.9 | DEFINED | see sub-rows | VA3-2 |
| 3.2.3 1) | 1594–1601 | def | Def. integral model: faithfully flat O-scheme M with continuous G(A_f^p)-action and equivariant M_L ≅ Sh_H(G,X)_L |  | DEFINED | FullPrimeToPICM.model_flat/model_surjective/action (Conditional/FullPrimeToPHeckeICM.lean); TargetMSourceFaithfulInput.genericIso{,_over,_equivariant} (Vasiu/TargetMSourceFaithful.lean) — continuity of the action encoded through the compact-open quotient system | VA3-2 |
| 3.2.3 1') | 1602–1609 | def | Def. morphisms of integral models (equivariant, inducing the natural generic map) | 2.9 | ABSENT? | no general notion of morphism of integral models (only comparison maps in HeckeEquivariantICM) | VA3-2 |
| 3.2.3 2) | 1610–1615 | def | Def. smooth (normal) integral model: ∃H0 with M/H2→M/H1 finite étale between smooth f.t. schemes; M pro-étale over M/H0 |  | DEFINED | IsSmoothLevelTower (Conditional/FiniteLevelIntegralModels.lean); FullPrimeToPICM.isProEtaleAtBaseLevel; IsVasiuProEtaleCover — pro-étale clause and flatness are PROVED from tower + limit (FullPrimeToPSourceConstruction, FullPrimeToPTowerGeometry) | VA3-2 |
| 3.2.3 2') | 1616–1618 | def | Def. quasi-projective / projective / proper integral model (via M/H0) |  | ABSENT |  | VA3-2 |
| 3.2.3 3) | 1619–1624 | def | Def. EP (resp. EEP, REP): for healthy regular (almost healthy normal, R-healthy) Y, Y_L→T_L extends uniquely |  | DEFINED | HasExtensionProperty (Conditional/IntegralCanonicalModelGeometry.lean), parameterized by HealthyRegularTestClass — source-faithful healthyRegularTestClass exists (conditional on Faltings) but carriers use smoothTestClass; EEP/REP absent | VA3-2 |
| 3.2.3 4) | 1625–1626 | def | Def. WEP / SEP (tests: abstract very healthy / regular formally smooth over same-e DVR) |  | ABSENT |  | VA3-2 |
| 3.2.3 5) | 1627–1628 | def | Def. QEP / LEP / QEEP (quasi-compact or locally healthy tests) |  | ABSENT |  | VA3-2 |
| 3.2.3 6) | 1629–1631 | def | Def. integral canonical model = smooth integral model over O_(v) with the EP (local ICM over completion) |  | DEFINED | IsFullPrimeToPCanonicalModel (Conditional/FullPrimeToPCanonicalModel.lean); FullPrimeToPICM — GL2 instance modularFullPrimeToPICM needs open ModularLevelwiseExtension (Vasiu/ModularFullPrimeToPICM.lean) | VA3-2 |
| 3.2.3.0 | 1632–1635 | remark | ≈ Other extension properties can be defined starting from quasi healthy schemes, or from locally healthy schemes… |  | - |  | VA3-2 |
| 3.2.3.1 | 1636–1658 | remark | ≈ 0) Allowing (G,X) and v to vary we get that def. 3) to 5) of 3.2.3 make sense for any DVR which is a faithfull… | 3.2.3, 3.2.2 2), 3.2.2 3), 3.2.2 4) | KNOWN-ISSUE | see sub-rows — item 6) descent direction false | VA3-2 |
| 3.2.3.1 0) | 1637–1638 | remark | EP notions make sense over any faithfully flat DVR; 2) needs H open | 3.2.3 | - |  | VA3-2 |
| 3.2.3.1 1) | 1639–1640 | remark | EEP ⇒ EP ⇒ WEP; e<p-1: WEP ⇒ SEP | 3.2.2 2), 3.2.2 3) | ABSENT |  | VA3-2 |
| 3.2.3.1 2) | 1641–1644 | remark | Quotients M/H0 of a normal integral model with EP are separated |  | ABSENT |  | VA3-2 |
| 3.2.3.1 3) | 1645–1646 | remark | EP iff for Y_red iff for components of the normalization |  | ABSENT |  | VA3-2 |
| 3.2.3.1 4) | 1647–1648 | remark | EP ⇒ LEP and QEP; EEP ⇒ QEEP |  | ABSENT |  | VA3-2 |
| 3.2.3.1 5) | 1649–1650 | remark | EP passes to Zariski closures of generic closed subschemes and to normalizations in pro-étale generic covers |  | PROVED | hasExtensionProperty_normalization_of_isGenericallyNormal, hasExtensionProperty_of_isNormalizationOfIn (Conditional/NormalizationLifting.lean) — normalization half only, for generically normal test classes (proved for smoothTestClass, not for healthyRegularTestClass); Zariski-closure half absent | VA3-2 |
| 3.2.3.1 5') | 1651–1652 | remark | EP passes along Y→Y1 that is an isomorphism on generic fibres |  | PROVED? | hasExtensionProperty_of_iso (Conditional/IntegralCanonicalModelGeometry.lean) — only for isomorphisms, source allows any generic-iso morphism | VA3-2 |
| 3.2.3.1 6) | 1653–1655 | remark | For a pro-étale cover Y1→Y: Y1 has EP iff Y has (via 3.2.2 4) C)) | 3.2.2 4), 3.2.3 | KNOWN-ISSUE | hasExtensionProperty_of_levelwise (Conditional/ProEtaleExtensionPropertyDescent.lean) is the valid ascent form — descent half false: docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md §3 S1; docs/SOURCE_FAITHFUL_ACTUAL_BOUNDARY.md; ROADMAP §2; counterexample Vasiu/StandardModularLevelThreeNoExtensionProperty.lean | VA3-2 |
| 3.2.3.1 7) | 1656–1658 | remark | A regular formally smooth O-scheme with SEP is determined by its generic fibre |  | ABSENT | SEP uniqueness; repo proves uniqueness only via EP (see 3.2.4) | VA3-2 |
| 3.2.3.2 | 1659–1661 | para | ≈ Let M be a smooth integral model of Sh_H(G,X) over O. Let H_0 be a compact open subgroups of G(A_f^p) such tha… |  | - | setup for the Proposition | VA3-2 |
| 3.2.3.2 Proposition | 1662–1691 | prop | ≈ a) If M has the SEP (resp. WEP or EP) then M/H_0 has the following extension type property: If (Y,U) is an ext… | 3.2.2, 3.2.3.1 2), 3.2.3 ; BLR, Th. 3, p. 61; BLR, p. 72; BLR, p. 62 | HYPOTHESIS | see sub-rows | VA3-2 |
| 3.2.3.2 a) | 1663–1665 | prop | If M has SEP/WEP/EP, M/H0 has the extensible-pair extension property for the corresponding test class |  | HYPOTHESIS | Va3ExtensiblePairDescent; AllLevelCoverWithEP.hasExtensiblePairExtensionProperty (Conditional/ExtensiblePairExtension.lean); targetM_finite_extensiblePairExtension (Vasiu/TargetMSourceFaithful.lean) — consequence proved given the purity/healthy-cover descent input | VA3-2 |
| 3.2.3.2 b) | 1666–1691 | prop | If M has SEP + valuative properness: maximality i) (bijection on O^sh-points) and ii) finiteness of proper generic-iso maps from M^0/H0 | 3.2.2, 3.2.3.1 2), 3.2.3 ; BLR, Th. 3, p. 61; BLR, p. 72; BLR, p. 62 | ABSENT |  | VA3-2 |
| 3.2.3.2 Expectations | 1692–1721 | expect | ≈ Under the hypotheses of b) above we expect that the following statements can be proved without assuming that M… |  ; BLR, p. 166; BLR, 6.2; BLR, Lemma 4, p. 155; Mu1, p. 112; Ma, Th. 38 | - | expectations iii), iv) | VA3-2 |
| 3.2.3.2.1 | 1722–1734 | remark | ≈ 1) We call the part of i) of 3.2.3.2 b) involving O^sh-valued points as the maximality property. 2) We think i… | 3.2.3.2 b), 3.2.3.2, 6.4.1, 6.4.6 ; Va6 | - |  | VA3-2 |
| 3.2.3.3 | 1735–1747 | prop | O→O1 faithfully flat, same e: WEP/SEP iff after base change; henselian + formally étale: EP iff; e=1: REP iff | 3.2.3, 3.2.2.1, 3.2.2.4 b) | PROVED? | hasExtensionProperty_baseChange, hasExtensionProperty_descent, baseChange_isICM, descent_isICM (Conditional/ICMExtensionPropertyBaseChange.lean) — part 2) only, relative to HealthyRegularBaseChangeTheorem (an input except for smoothTestClass); parts 1), 3) absent | VA3-2 |
| 3.2.3.4 | 1748–1751 | remark | ≈ We do expect that the condition on O of being a henselian DVR used in 3.2.3.3 2) is not needed. For this we ne… | 3.2.3.3 2) | - | healthyRegularBaseChange_etale (Conditional/ICMExtensionPropertyBaseChange.lean) for smoothTestClass — expectation | VA3-2 |
| 3.2.4 | 1752–1756 | remark | G unramified, H hyperspecial, p>2: an ICM is unique up to unique isomorphism | 3.2.3.1 7), 3.2.2 1), 3.2.8 ; Mi3, 4.7 | PROVED? | icm_uniquely_isomorphic (Conditional/IntegralCanonicalModelGeometry.lean); equivariant_icm_uniquely_isomorphic (Conditional/HeckeEquivariantICM.lean) — proved for the legacy single-object predicate (Mathlib Smooth + EP), which real all-level models do not satisfy; no uniqueness theorem for IsFullPrimeToPCanonicalModel; source route via SEP (3.2.3.1 7)) not formalized | VA3-2 |
| 3.2.5 | 1757–1762 | conj | Milne conjecture: G unramified at p, H hyperspecial ⇒ ICM of Sh_H(G,X) exists |  ; Mi4 | ABSENT | Milne conjecture = global target (Target M) | VA3-2 |
| 3.2.6 | 1763–1783 | def | Notation: quadruples (G,X,H,v), triples; Sh_p(G,X,H); maps of quadruples | 3.2.7 2), 3.2.7 | HYPOTHESIS? | ShimuraDatumBoundary, IntegralModelAtP — abstract quadruple data | VA3-2 |
| 3.2.7 | 1784–1793 | remark | ≈ 1) Milne's conjecture can be reformulated: any quadruple (G,X,H,v) has an integral canonical model. 2) If a qu… |  | ABSENT | see sub-rows | VA3-2 |
| 3.2.7 1) | 1785–1787 | remark | Milne conjecture reformulated: every quadruple has an ICM |  | - |  | VA3-2 |
| 3.2.7 2) | 1788–1793 | remark | ICM existence/isomorphism class independent of the hyperspecial H (via 3.2.7.1) |  | ABSENT | cited in Lean docstrings only | VA3-2 |
| 3.2.7.1 | 1794–1949 | para | Aut(Sh(G,X)) permutes hyperspecial subgroups of G(Q_p) transitively (+ remarks 3)-12) of 3.2.7) | 2.4.3, 3.3.3, 3.2.6, 2.4.0, 6.4.2, 3.2.4, 3.2.3, 3.2.1.4 5) ; Ti, p. 47; Mi3, 4.9; Mi3, p. 513; Mi4, Ch. 2; Va5 | ABSENT |  | VA3-2 |
| 3.2.7 3) | 1842–1885 | para | Categories qf-Sh / tr-Sh with finite maps have quasi fibre products; SQSPT construction | 3.2.6, 2.4.0, 6.4.2, 3.3.3 | ABSENT |  | VA3-2 |
| 3.2.7 4) | 1886–1893 | para | Category ICM-Sh of quadruples with ICM; functoriality of ICMs under finite maps | 3.2.4, 3.2.3 | ABSENT |  | VA3-2 |
| 3.2.7 5) | 1894–1911 | para | Healthy vs abstract very healthy: intrinsic alternative definitions | 3.2.3, 3.2.1.4 5), 3.2.9, 3.2.3 6), 3.5.1, 3.2.3.2.1, 3.2.3.1 1) ; Mi3, p. 513; Mi4, Ch. 2; Va5 | ABSENT |  | VA3-2 |
| 3.2.7 6) | 1912–1913 | para | Philosophy: healthy regular schemes = largest natural class containing smooth schemes |  ; Va6 | ABSENT |  | VA3-2 |
| 3.2.7 7) | 1914–1915 | para | Why faithful flatness is required in 3.2.3 1) | 3.2.3 1) | ABSENT |  | VA3-2 |
| 3.2.7 8) | 1916–1930 | para | Hodge type Shimura varieties as moduli of abelian schemes with Hodge cycles | 2.5, 3.2.3, 5.6.5, 3.2.2, 3.2.1.4 6), 3.2.3.4, 3.2.1.2, 5.4 ; Va2; Mi1, paragraph 9, p. 343-345 | ABSENT |  | VA3-2 |
| 3.2.7 9) | 1931–1933 | para | Aut((G,X,H)) and its action on ICMs | 3.1.3.2, 3.1.3 ; De2, 1.2.8 (ii) | ABSENT |  | VA3-2 |
| 3.2.7 10) | 1934–1935 | para | For any isogeny G1→G^der there is a cover (G0,X0,H0,v0)→(G,X,H,v) with G0^der = G1 |  ; MS, 3.4 | ABSENT | used by GST 8.2.4 and Va3 6.2.4, 6.8.0 | VA3-2 |
| 3.2.7 11) | 1936–1947 | para | Reduction to Q-simple adjoint factors via finite maps f, f1 | 2.12 1), 3.1.4 | ABSENT |  | VA3-2 |
| 3.2.7 12) | 1948–1949 | para | Advantage of triples over quadruples for finite maps | 6.4.5, 3.2.2 4), 6.2.3 | ABSENT |  | VA3-2 |
| 3.2.8 | 1950–1953 | example | Tori: unique hyperspecial H_T; Sh of a torus has an ICM (normalization of O_(v) in E) | 2.6 ; Mi4, 4.11 | ABSENT |  | VA3-2 |
| 3.2.9 | 1954–1960 | example | Siegel modular varieties have ICMs (moduli of p.p. abelian schemes with level) |  ; De1, 4.21; Mu; Mi4, p. 170-171 | ABSENT | Siegel ICM (Mumford + EP from [Mi4]); Lean only cites it for finiteness of normalization | VA3-2 |
| 3.2.10 | 1961–1964 | def | ≈ We call an injective map (T,h,H_T,v_T)↪ (G,X,H,v), with T a maximal torus of G, a special quadruple of (G,X,H,… |  | ABSENT |  | VA3-2 |
| 3.2.11 | 1965–1975 | lemma | Every quadruple has (plenty of) special quadruples | 3.1.4 | ABSENT |  | VA3-2 |
| 3.2.12 | 1976–1978 | para | ≈ Let (G,X,H,v) be an arbitrary quadruple. It can have more than one smooth integral model over O_(v) (or O_(v))… |  ; Va2 | - |  | VA3-2 |
| 3.2.12 Fact | 1979–1986 | fact | e<p-1: normal integral models with SEP are isomorphic to M_O | 3.2.3.2 b) ; Na; Vo | ABSENT |  | VA3-2 |
| 3.2.12.1 | 1987–1991 | remark | ≈ If e≥ p-1 and (X)>0 we do not know if (or when) M_O has the SEP. |  | - |  | VA3-2 |
| 3.2.13 | 1992–1998 | fact | Normal integral models over W(k(v)^-) with f.t. quotients descend to an étale DVR extension of O_(v) | 3.1.3.1 | PROVED? | descent_isICM, icm_descended_uniquely_isomorphic (Conditional/ICMExtensionPropertyBaseChange.lean) — only the EP/ICM descent along a base map under the base-change boundary; descent of M/H0 via Claim 3.1.3.1 absent | VA3-2 |
| 3.2.13.1 | 1999–2002 | para | ≈ There are variants of descent when we work with an arbitrary DVR O faithfully flat over O_(v), instead of O_(v… | 3.2.3.2 iii), 3.1.3.1 | - |  | VA3-2 |
| 3.2.14 | 2003–2011 | remark | Injective map + nested hyperspecials ⇒ Sh_{H^p×H}(G,X) → Sh_{H^p×H1}(G1,X1)_E is a closed embedding | 3.3.1 ; De1, 1.15 | HYPOTHESIS | Va3CompactLevelGenericClosedEmbedding (Conditional/Va3ComponentNormalization.lean and Va3CompactLevel*.lean) — closed embedding of Sh_{H^p×H} into Sh_{H^p×H1} is an input | VA3-2 |
| 3.2.15 | 2012–2017 | remark | Injective map of quadruples with ICMs: M = normalization of closure in M1; if G^der=G1^der, open-closed | 3.2.14, 3.2.12, 3.4.1 ; De1, 3.8 | HYPOTHESIS | Va3Remark3215CompactLevelOpenClosed (Conditional/Va3ComponentNormalization.lean); va3Remark3215CompactLevelOpenClosed_of_icm (Conditional/Va3Remark3215CompactLevelDerived.lean) — derived only from legacy finite-level ICM hypotheses | VA3-2 |
| 3.2.16 | 2018–2021 | remark | Products: ICM of a product = product of ICMs | 3.1.5 | ABSENT |  | VA3-2 |
| 3.2.17 | 2022–2024 | proof | ≈ Let D be a Dedekind ring flat over Z[1/2]. Let (Y,U) be an extensible pair, with Y a very healthy regular sche… | 3.2.2 1) | HYPOTHESIS | FaltingsHealthyTheorem (Conditional/HealthyRegularScheme.lean) — proof of 3.2.2 1),3) not formalized | VA3-2 |
| 3.2.17 Step A | 2025–2035 | step | Reduce to principally polarized B_U=(A×A^t)^4 (Zarhin) with level N; reduce to complete local R0 | 3.2.1 8), 3.2.2 3) ; FC, 2.7; FC, 1.10 a); Za; N; Fa4 | ABSENT |  | VA3-2 |
| 3.2.17 Step B | 2036–2045 | step | d=1: extend p-divisible group via finite flat p^n-torsion, then the abelian scheme via toroidal compactification | 3.2.1.1 9) ; Ra, 3.3.6; Fa4; FC; Hart, 11.3 of p. 279 | KNOWN-ISSUE | Faltings–Chai-style section argument wrong; corrected in Vasiu, A purity theorem for abelian schemes, Michigan Math. J. 52 (2004) (docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md §3; streamlined §8 item 8) | VA3-2 |
| 3.2.17 Step C | 2046–2049 | step | Induction on d: extend over punctured spectra R_y |  | ABSENT |  | VA3-2 |
| 3.2.17 Step D | 2050–2058 | step | Lift B1 over R0/x to Y0 using deformation theory (Grothendieck–Messing) | 3.2.2 1), 3.2.2 3) | ABSENT |  | VA3-2 |
| 3.3 | 2059–2061 | para | ≈ Let p be a rational prime and let (G,X,H) be an arbitrary triple, with H a hyperspecial subgroup of G(Q_p). |  | - |  | VA3-3 |
| 3.3.1 | 2062–2066 | para | Sh_H(G,X)(C) = G(Z_(p))\(X × G(A_f^p))/Z(G)^p |  ; Mi3, 4.11 | PROVED? | fineLevelThreeComplexUniformization; StandardModularAdelicPeriod* (GL2) — point-valued, GL2 level 3 only | VA3-3 |
| 3.3.2 | 2067–2073 | lemma | G(A_f^p) permutes transitively the connected components of Sh_H(G,X)_C | 3.3.1, 3.2.7 9) ; De1, 2.5; MS, 3.4; Mi4, 4.19 | PROVED? | toricClassAction_transitive (Vasiu/StandardModularVa3ComponentAction.lean); general: Va3TargetComponentStabilizerData (Conditional/Va3SourceIntegralComponentCore.lean) is HYPOTHESIS — only the toric class-set model of GL2 components | VA3-3 |
| 3.3.3 | 2074–2079 | cor | G(Z_(p)) permutes transitively the connected components of X |  | ABSENT |  | VA3-3 |
| 3.4 | 2080–2100 | para | ≈ Let Sh(G,X) be an arbitrary Shimura variety. In essence there are four methods of constructing good integral m… | 3.2.8, 3.2.9, 6.1.2, 6.2.2, 3.2.14, 3.2.7 9), 3.2.15, 5.1 ; Mi4, 4.11 and 4.13 | - | four methods of constructing integral models | VA3-3 |
| 3.4.1 | 2101–2163 | prop | Normalization M of the closure of Sh_H(G,X) in M1_{O(v)} is a normal integral model; EP etc. inherited from M1 | 2.11, 3.2.14 | PROVED? | finiteNormalizationTheorem_dedekind/_normal (Conditional/ArithmeticSchemeNormalizationFinite.lean); 3.2.3.1 5) row — finiteness of normalization and EP ascent only; "normal integral model" conclusion not assembled | VA3-3 |
| 3.4.1.1 | 2164–2167 | remark | ≈ The above Proposition as well as 3.4.2 and 3.4.3 below remain true if H and H_1 are just compact open subgroup… | 3.4.2, 3.4.3 | ABSENT |  | VA3-3 |
| 3.4.2 | 2168–2176 | remark | ≈ The above proof shows that M is a pro-étale cover of a normal scheme of finite type over O_(v). As O_(v) is a … |  ; Ma, p. 85 | ABSENT |  | VA3-3 |
| 3.4.3 | 2177–2182 | remark | ≈ For any compact open subgroup H_0 of G(A_f^p) small enough, M/H_0 is the normalization of a closed subscheme o… |  | ABSENT |  | VA3-3 |
| 3.4.4 | 2183–2186 | cor | If M1 has EP: the normalization M is an ICM iff it is formally smooth over O_(v) |  | PROVED? | isIntegralCanonicalModel_of_isNormalizationOfIn (Conditional/IntegralCanonicalModelGeometry.lean) — legacy predicate; formal smoothness ⇒ smooth not derived | VA3-3 |
| 3.4.5 | 2187–2195 | expect | ≈ Let M be a smooth integral model of a quadruple (G,X,H,v) over a DVR O. Let p be the rational prime divided by… | 6.4.2.1, 3.4.5.1 ; Va2 | - | expectation (pro-étaleness of M → M/H0) | VA3-3 |
| 3.4.5.1 | 2196–2208 | prop | e<p-1, finite C acting freely on R[1/p] (R regular formally smooth), ∣C∣ prime to p or =p with factoriality ⇒ C acts freely on R |  | ABSENT | tame-invariant étaleness lemmas (Verified/TameInvariantEtale.lean) are related but do not state this | VA3-3 |
| 3.4.5.2 | 2209–2239 | para | ≈ Let M be a torsion free V-module separated with respect to the π_V-topology, and let 1_M be its identity autom… | 3.4.5.3 | ABSENT |  | VA3-3 |
| 3.4.5.2 Step a) | 2240–2249 | step | ≈ From the fact that R_1^C is a local UFD, we deduce that the Picard group of Spec(R_1^C) is trivial and isomorp… |  ; Ma, Th. 38 | ABSENT |  | VA3-3 |
| 3.4.5.2 Step b) | 2250–2253 | step | ≈ If the image of y in k_1 is not in k_2, then we deduce by reasons of dimension that k_1 is obtained from k_2 b… |  | ABSENT |  | VA3-3 |
| 3.4.5.2 Step c) | 2254–2257 | step | ≈ Let now y=1+π_1y_0, with y_0∈ R_1. So y^p is congruent to 1+pπ_1(y_0+y_0^p) modulo π_1^p+1R_1^C (or modulo π_1… |  | ABSENT |  | VA3-3 |
| 3.4.5.2 Step d) | 2258–2261 | step | ≈ Now by trivial induction on n, we can assume that y is congruent to 1 modulo π_1^n+1R_1 (if y=1+π_1^ny_0, with… |  | ABSENT |  | VA3-3 |
| 3.4.5.2 Step e) | 2262–2270 | step | ≈ This implies, as R_1^C and R_1 are complete with respect to the π_1-topology, that we can assume that y^p=1. A… | 3.4.5.1 | ABSENT |  | VA3-3 |
| 3.4.5.4 | 2271–2278 | remark | ≈ 1) It is an easy exercise now to see that once we assume in 3.4.5.1 that Spec(R^C⊗_V V_1) is a locally factori… | 3.4.5.1, 3.5.1, 3.5.3, 3.4.5.2 | ABSENT |  | VA3-3 |
| 3.4.6 | 2279–2284 | remark | ≈ We come back to 3.4.1 to 3.4.3. In practice p is different from 2 and then we can take H_0 to be a product of … | 3.4.1, 3.4.3 | ABSENT |  | VA3-3 |
| 3.4.7 | 2285–2295 | cor | M1 with EP, Siegel and p large: normalization M is an ICM (formal smoothness automatic) | 3.2.12, 3.2.9, 4.1, 3.4.1 | ABSENT |  | VA3-3 |
| 3.4.8 | 2296–2299 | def | Def. (quasi-)strongly smooth / normal integral models (Galois finite levels) | 3.2.3 1) | ABSENT |  | VA3-3 |
| 3.4.8.1 | 2300–2304 | remark | ≈ If M is a (quasi-) strongly normal integral model of Sh_H(G,X) over O having the SEP, then any smooth integral… | 3.2.7 | ABSENT |  | VA3-3 |
| 3.5 | 2305–2307 | para | ≈ Let (G,X,H,v) be an arbitrary quadruple and let p be the rational prime divided by v. |  | - |  | VA3-3 |
| 3.5.1 | 2308–2322 | def | Def. extended integral canonical model (G(A_f^p)×H-action) |  | ABSENT |  | VA3-3 |
| 3.5.2 | 2323–2326 | remark | ≈ The O_(v)-scheme Mtil is determined by the integral canonical model Mtil/H, being the normalization of Mtil/H … | 3.2.7 2) | ABSENT |  | VA3-3 |
| 3.5.3 | 2327–2345 | problem | ≈ For ~ H a compact open subgroup of G(A_f^p)× H determine the type of singularities of ~ M/~ H. | 4.2, 4.3 ; De3, 3.1; Fa3 | - | problem | VA3-3 |
| 4.1 | 2346–2451 | para | ≈ As G contains the group of multiplications by scalars (cf. Definition 1 of 2.5), our tensors are in spaces of … | 2.5 ; MS, Ch. 2; A, p_A,(v_α)_α,k; De1, 4.7; A, p_A,(l_N)_N | - |  | VA3-3 |
| 4.1.0 | 2452–2484 | para | ≈ For N let K(N):=g∈ GSp(W,ψ)(L⊗Zhat) g, mod N is the identity . Then the set Sh_K(N)(GSp(W,ψ),S)(C) is in one t… | 4.1.1, 4.1.2 ; De1, 4.21; Mu; De1, 1.15 and 5.9; A, p_A,(l_N)_N | ABSENT |  | VA3-3 |
| 4.1.3 | 2485–2561 | lemma | Hodge-type Sh(G,X) as moduli of p.p. abelian schemes with Hodge cycles t_α over complex bases | 4.1.2, 4.1.1, 4.1.0 ; N; A, p_A,(t_α)_α,k; De3, p. 36 | ABSENT |  | VA3-3 |
| 4.1.4 | 2562–2582 | remark | ≈ A similar result can be proved if, instead of Sh(G(W,ψ),S) and Sh(G,X), we work with M:=Sh_K_p(G(W,ψ),S) and N… |  | ABSENT |  | VA3-3 |
| 4.1.5 | 2583–2589 | remark | ≈ Later on we need a formal version of 4.1.3 and 4.1.4. We work under the hypotheses of 4.1.3 with R=C[[z_1,...,… | 4.1.3, 4.1.4 ; Fa3, rm iii) after Th. 10; Fa1 | ABSENT |  | VA3-3 |
| 4.1.6 | 2590–2594 | remark | ≈ Sometimes it is more convenient to work with families (s_α)_α such that G is the subgroup of GL(W) (and not of… | 5.2.9, 4.1 | ABSENT |  | VA3-3 |
| 4.2 | 2595–2604 | para | ≈ Till the end of 4 the notations to be introduced are independent of the ones in 4.1. Let W be a finite vector … | 4.1 | - |  | VA3-3 |
| 4.2.1 | 2605–2620 | notation | ≈ Any time we have a situation as above, we denote by π() (or by π_W()) the projector of (W) defined by π()(x)=x… |  | - |  | VA3-3 |
| 4.2.2 | 2621–2651 | prop | Reductive Lie algebras g ⊂ g1 ⊂ gl(W): g recovered as the stabilizer of projector/Killing tensors |  | PROVED? | targetLie_le_degreeFourTensorStabilizer_of_perfectForms (Conditional/DerivedAdmissibleTensorInvariance.lean) — forward inclusion Lie(G) ⊆ stabilizer only, conditional on EndLieTraceKillingData; recovery/reductivity absent (SOURCE_LEDGER) | VA3-3 |
| 4.2.3 | 2652–2658 | remark | ≈ Let f (G,X)↪ (G(W,ψ),S) be an injective map. If in 4.2.2 we take =(G) and =(W,ψ), then for any maximal element… | 4.2.2 | ABSENT |  | VA3-3 |
| 4.3 | 2659–2661 | para | ≈  |  | - |  | VA3-4 |
| 4.3.1 | 2662–2675 | def | ≈ Let (G,X) define an arbitrary Shimura variety. A pair (G_1,X_1) is called an enlargement of (G,X) if there is … |  | ABSENT |  | VA3-4 |
| 4.3.1.1 | 2676–2689 | para | ≈ Let now (G,X) be of Hodge type and let f(G,X)↪ (G(W,ψ),S) be an injective map. From 4.2.2 and 4.2.3 we deduce … | 4.2.2, 4.2.3 | ABSENT |  | VA3-4 |
| 4.3.2 | 2690–2770 | para | ≈ We consider now the following situation. Let (W,ψ) be a symplectic space over a field of characteristic zero. … | 4.2.2 ; Bou1, p. 57 | ABSENT |  | VA3-4 |
| 4.3.3 | 2771–2779 | notation | ≈ Let ~ W be a finite vector space over a field k of characteristic zero and let ~ be the Lie algebra of a semis… |  | ABSENT |  | VA3-4 |
| 4.3.4 | 2780–2805 | def | Def. modules M enveloping a tensor family; relative (ψ) context | 4.3.5 | DEFINED? | EnvelopingDatum, IsWellPositioned (Vasiu/Va3RankTwoGoodEmbedding.lean) — rank-two symplectic GL2 case with empty tensor family only | VA3-4 |
| 4.3.5 | 2794–2805 | def | Def. Z_(p)-well positioned / very well positioned tensor family (reductive Zariski closures for all enveloping M) |  | DEFINED? | IsWellPositioned / IsGoodEmbedding (Vasiu/Va3RankTwoGoodEmbedding.lean) — GL2 rank two only; general well/very-well positioned families absent | VA3-4 |
| 4.3.6 | 2806–2836 | remark | ≈ 0) Warning: if H extends to a reductive group over O, we do not require that the extension of it to R is isomo… | 3.1.6.1, 3.1.6 | ABSENT |  | VA3-4 |
| 4.3.6 Definition | 2837–2842 | def | ≈ A faithful representation _T:T↪ GL(V) of a split torus over an arbitrary field ~ k is called p Lie recoverable… |  | ABSENT |  | VA3-4 |
| 4.3.6 Proposition | 2843–2884 | prop | Criteria for the Zariski closure of H0 in GL(M0) to be reductive | 4.3.3, 4.3.10, 4.3.7 4), 4.3.10.2, 3.1.6 ; Bo, 7.1; SGA3, Vol. II, 3.6 of p. 48; SGA3, Vol. III, 4.1.2 of p. 172; SGA3, Vol. III, p. 313-314; SGA3, Vol. III, 1.5 of p. 329 | PROVED? | closureIsFullStandardGL2_of_eq_bot, realization_isWellPositioned (Vasiu/Va3RankTwoGoodEmbedding.lean) — GL2 rank-two Zariski closure only | VA3-4 |
| 4.3.7 | 2885–2938 | remark | ≈ 1) We could have worked out 4.3.4 without the relative context, i.e. with respect to ψ. The relative context i… | 4.3.4, 4.3.10 b), 4.3.5, 4.3.6 3), 4.35 ; Va1, 3.7.4; BT, 3.2.15; Ma, Ch. 12 | ABSENT |  | VA3-4 |
| 4.3.8 | 2939–2944 | remark | ≈ The tensors which give a lot of information about the modules enveloping them, are projections and isomorphism… |  | ABSENT |  | VA3-4 |
| 4.3.9 | 2945–2948 | remark | ≈ If H_1 is a reductive subgroup of H with H_1^der=H^der, then any weakly O-well positioned family of tensors (w… | 3.1.6, 4.3.5 | ABSENT |  | VA3-4 |
| 4.3.10 | 2949–2968 | prop | Existence of Z_(p)-well positioned families (a) for large p; b) via π(g), B, B*) | 4.3.2, 4.3.7 | ABSENT |  | VA3-4 |
| 4.3.10 Case a) | 2969–2978 | step | ≈ Let (M):=(⊗ S)∩(M). We have (M)=π()((M)) and so (M) is direct summand of (M,ψ):=(GSp(M,ψ)). Let A:=(((M,ψ)/(M)… |  | ABSENT |  | VA3-4 |
| 4.3.10 Claim 1 | 2979–3026 | claim | ≈ We have A=0. This results from the following facts. | 3.1.2.1 c), 4.3.5 ; Bou1, p. 41; SGA3, Vol. 3, p. 12; Ti, 3.8.1; Hart, ex. 4.11 p. 107 | ABSENT |  | VA3-4 |
| 4.3.10 Case b) | 3027–3031 | step | ≈ We can assume, cf. 4.3.7 5^), that R is a noetherian excellent strictly henselian local ring, that R/m is an a… | 4.3.7 ; Ma, 31.A | ABSENT |  | VA3-4 |
| 4.3.10 Part 1 | 3032–3035 | step | ≈ The integrality of π(_0) gives us a direct sum decomposition (M)=_0(M)⊕_0(M)^ and the integrality of B and B^*… |  | ABSENT |  | VA3-4 |
| 4.3.10 Claim 2 | 3036–3049 | claim | ≈ The subscheme G_0(M)^ad is a subgroup of Aut(_0(M)). It is an adjoint group over R having _0(M) as its Lie alg… | 3.1.2.1 c) | ABSENT |  | VA3-4 |
| 4.3.10 Part 2 | 3050–3066 | step | ≈ Let _0(M)=_α∈_α be a Weyl direct sum decomposition of _0(M) with respect to a system of roots associated to th… | 3.1.2.1 a) ; Ti, 3.1.1 | ABSENT |  | VA3-4 |
| 4.3.10 Claim 3 | 3067–3147 | claim | ≈ There is a subtorus T of GL(M) having as its Lie algebra. First we remark that T_S is well defined (it is the … | 3.1.2.1 c) ; SGA3, Vol. 3, p. 172; Bo, 14.14; BLR, Th. 1 of 4.4; Ti, 3.1.1 | ABSENT |  | VA3-4 |
| 4.3.10.1 | 3148–3162 | remark | ≈ 1) Proposition 4.3.10 b) remains true if instead of Q (and Z_(p)) we work with an arbitrary field K of charact… | 4.3.10 b), 4.3.10 a), 4.3.10 | ABSENT |  | VA3-4 |
| 4.3.10.2 | 3163–3170 | para | ≈ With the notations of 4.3.2, we assume that there is a projection π_0 of (W) on _0, annihilated by _0, and tha… | 4.3.2, 4.3.10 b), 4.3.7 4) | ABSENT |  | VA3-4 |
| 4.3.10.3 | 3171–3174 | para | ≈ The family of tensors of 4.3.10 a) is not so suited for explicit computations, while the one of 4.3.10 b) is. … | 4.3.10 a), 4.3.10 b), 4.3.10 | ABSENT |  | VA3-4 |
| 4.3.11 | 3175–3177 | example | ≈ We consider the case of Shimura varieties of PEL type, to emphasize that the (incipient) idea of using Z_(p)-v… |  ; LR; Ko, Ch. 5 | ABSENT |  | VA3-4 |
| 4.3.11 Claim | 3178–3200 | claim | ≈ The elements of _B form a family of tensors which is strongly Z_(p)-very well positioned with respect to ψ for… | 3.1.2.1 c), 3.1.2.1 a), 3.1.6 ; Sh, 2.1; Bou1, p. 41; Ko, Ch. 5 | ABSENT |  | VA3-4 |
| 4.3.12 | 3201–3206 | remark | ≈ We start with an injective map (G,X)↪ (G(W,ψ),S). Let B we the subalgebra of End(W) formed by elements fixed b… | 2.3, 4.3.10 ; Mi4, p. 161 | ABSENT |  | VA3-4 |
| 4.3.13 | 3207–3210 | step | ≈ We consider a situation of the form T↪ GL(M) with T the maximal torus of the center of a reductive subgroup G … | 4.3.7, 4.3.7 7) | ABSENT |  | VA3-4 |
| 4.3.14 | 3211–3213 | remark | ≈ Let G_0↪ G↪ G(W,ψ) be monomorphisms between reductive groups over Q. Let p be a rational prime. We assume the … |  | ABSENT |  | VA3-4 |
| 4.3.14 Fact | 3214–3221 | fact | ≈ The family of tensors (v_α)_α_0 can be enlarged (by adding only tensors of degree 2) to a family of tensors (v… | 4.3.13, 4.3.9 | ABSENT |  | VA3-4 |
| 4.3.15 | 3222–3225 | remark | ≈ Let O be a DVR and let (M,ψ) be a symplectic space over its field of fractions K. Let O_1 be a DVR which is an… |  | ABSENT |  | VA3-4 |
| 4.3.15.1 | 3226–3229 | para | ≈ Remark 4.3.15 remains true if instead of O_1 we work with the completion of O (the argument is the same). | 4.3.15 | ABSENT |  | VA3-4 |
| 4.3.16 | 3230–3244 | para | ≈ Let O be a discrete valuation ring of mixed characteristic and let K be its field of fractions. Let M be a fre… | 4.3.11, 4.3.14 ; Ko, Ch. 5 | ABSENT |  | VA3-4 |
| 4.3.17 | 3245–3256 | remark | ≈ If in 4.3.4 we have W=W_1⊕ W_2 and ψ=ψ_1⊕ψ_2 (with (W_i,ψ_i) a symplectic space over K), if H_i is a reductive… | 4.3.4, 2.5 | ABSENT |  | VA3-4 |
| 5.1 | 3257–3276 | thm | Basic result: Hodge type, p>2 unramified, good tensor family of degree ≤2(p-2) ⇒ normalization N of the Siegel closure is an ICM |  | HYPOTHESIS | hodge_main (RequestProject/Main.lean): Prop-level assembly from supplied formal smoothness, EP, generic iso — no geometric content formalized | VA3-5 |
| 5.1.1 | 3277–3304 | step | ≈ Let f(G,X)↪(G(W,ψ),S) be an injective map for which there is a family of G-invariant tensors in spaces of the … | 4.3.4, 3.2.7.1, 3.2.9, 5.5 ; Mi3, 4.7 | ABSENT |  | VA3-5 |
| 5.1.2 | 3305–3420 | step | ≈ We start with an arbitrary point y(F)↪Nbar. From the definition of Nbar we deduce (cf. 3.4.2) the existence of… | 3.4.2, 3.2.9, 4.1, 5.1.3, 5.1.4, 5.1.5, 5.1.6, 5.1.7 ; Mi3, 4.9; De3, 3.1 | ABSENT |  | VA3-5 |
| 5.1.3 | 3381–3385 | step | (5.1.3) property of the moduli point/tensors in the proof of 5.1 |  | ABSENT |  | VA3-5 |
| 5.1.4 | 3386–3397 | step | (5.1.4) property in Step 1 of the proof of 5.1 |  | ABSENT |  | VA3-5 |
| 5.1.5 | 3398–3404 | step | (5.1.5) property in Step 1 of the proof of 5.1 |  | ABSENT |  | VA3-5 |
| 5.1.6 | 3405–3410 | step | (5.1.6) property in Step 1 of the proof of 5.1 |  | ABSENT |  | VA3-5 |
| 5.1.7 | 3411–3420 | step | (5.1.7) Hodge cycles defined over the moduli point (proved in 5.1.8) | 5.1.5, 5.1.6, 4.3.5, 4.3.6 1), 5.1.3, 5.14 | ABSENT |  | VA3-5 |
| 5.1.8 | 3421–3425 | para | ≈ Property 5.1.7 results from the fact that the family (t_α)_α of Hodge cycles of A_C is defined over K: from th… | 5.1.7 | ABSENT |  | VA3-5 |
| 5.2 | 3426–3430 | step | ≈ Sections 5.2.1 to 5.2.10, 5.2.13 and 5.2.14 we follow closely [Fa3]. The new things are 5.2.1.1 and the use of… | 5.2.1, 5.2.10, 5.2.13, 5.2.14, 5.2.1.1, 5.2.4 ; Fa3; Fa3, ending paragraph | ABSENT |  | VA3-5 |
| 5.2.1 | 3431–3464 | para | ≈ Let π be a uniformizer of V. As V is totally ramified over V_0, there is an Eisenstein polynomial f_e(T)∈ V_0[… |  ; T | ABSENT |  | VA3-5 |
| 5.2.1.1 | 3465–3468 | remark | ≈ The ring S_e/pS_e is a local ring with the property that any element of its maximal ideal is nilpotent. Its re… |  | ABSENT |  | VA3-5 |
| 5.2.2 | 3469–3488 | para | ≈ Keeping the notations of 5.1, let (M,_M,) be the evaluation at the thickening attached naturallly to the close… | 5.1 ; Me; Fa3 | ABSENT | Crystalline/* (Witt vectors, PD thickenings, Messing/Dieudonné crystal API) — infrastructure only; the source statement is not formalized | VA3-5 |
| 5.2.2.1 | 3489–3499 | para | ≈ Let (M_0,φ_0):=(M,_M)⊗_ReV_0. It is the contravariant Dieudonné-module of A_F. There is an isomorphism (M[1/p]… |  ; Fa3, Ch. 6 | ABSENT | Crystalline/* (Witt vectors, PD thickenings, Messing/Dieudonné crystal API) — infrastructure only; the source statement is not formalized | VA3-5 |
| 5.2.3 | 3500–3543 | para | ≈ Let be the integral closure of V in and let ^ be its p-adic completion. Let S_0 be the ring consisting of sequ… | 5.2.4 | ABSENT |  | VA3-5 |
| 5.2.3.1 | 3544–3553 | para | ≈ Let B_dR^+(V) be the completion of B^+(V)⊗ Q_p in the filtration topology. We have B_dR^+(V)/F^1(B_dR^+(V))=^:… |  | ABSENT |  | VA3-5 |
| 5.2.4 | 3554–3566 | para | ≈ There is an injective homomorphism of filtered rings i_V Re↪ B^+(V) defined by: T→π. It respects Frobenius lif… |  ; Fa3, Ch. 4 | ABSENT |  | VA3-5 |
| 5.2.5 | 3567–3641 | para | ≈ Let us return to the situation of 5.1. The integral version of Fontaine's comparison theorem [Fa3, Th. 7] prov… | 5.1, 5.2.6, 5.2.7, 5.2.8, 5.2.9, 5.2.10, 5.2.11, 5.2.12 ; Fa3, Th. 7 | ABSENT |  | VA3-5 |
| 5.2.6 | 3580–3582 | para | (5.2.6) crystalline/étale comparison property (Fa3) |  | ABSENT |  | VA3-5 |
| 5.2.7 | 3583–3585 | para | (5.2.7) comparison property |  | ABSENT |  | VA3-5 |
| 5.2.8 | 3586–3593 | para | (5.2.8) tensors t_α fixed by Frobenius, in F^0 |  | ABSENT |  | VA3-5 |
| 5.2.9 | 3594–3597 | para | (5.2.9) comparison property |  | ABSENT |  | VA3-5 |
| 5.2.10 | 3598–3603 | para | (5.2.10) key integrality claim (proved in 5.2.15) |  | ABSENT |  | VA3-5 |
| 5.2.11 | 3604–3612 | para | (5.2.11) comparison isomorphism property |  | ABSENT |  | VA3-5 |
| 5.2.12 | 3613–3641 | para | (5.2.12) reductivity of the Zariski closure G_Re (proved in 5.2.17) | 5.2.6, 5.2.7, 5.2.11, 5.2.13, 5.2.9, 5.2.8 | ABSENT |  | VA3-5 |
| 5.2.13 | 3642–3662 | para | ≈ The Q_p-vector spaces spanned by a Galois-invariant class w_ét∈ H_ét^1 [1/p]^⊗ 2n(n) (also called an étale Tat… | 5.2.3, 5.2.8 ; Fa3, Cor. 9 | ABSENT |  | VA3-5 |
| 5.2.14 | 3663–3671 | para | ≈ If n≤ p-2, then in the correspondence of 5.2.13, w_ét is integral (i.e an element of H_ét^1⊗ 2n(n)) if and onl… | 5.2.13 | ABSENT |  | VA3-5 |
| 5.2.15 | 3672–3756 | para | ≈ We now prove 5.2.10. This property results from the following observations. 1) Tensoring the isomorphism _1 wi… | 5.2.10, 5.2.3.1, 5.2.2.1 ; Fa1; Fa2; Fa3, introd. to Ch. 6; Fa1, 5.6; Fa5, the proof of Th. 4 | ABSENT |  | VA3-5 |
| 5.2.16 | 3757–3800 | prop | Principle B improvement: Galois-invariant étale tensors give crystalline tensors (de Rham comparison) |  ; Bl, 3.2 | ABSENT |  | VA3-5 |
| 5.2.17 | 3801–3804 | para | ≈ We are left with the proof of 5.2.12. We first remark that once we know that _Re is a reductive group scheme o… | 5.2.12, 5.2.1.1, 5.2.7, 5.2.8 ; SGA3, Vol. 3, p. 305 | ABSENT |  | VA3-5 |
| 5.2.17.1 | 3805–3813 | para | ≈ To prove that _Re is indeed a reductive group over Re we can move over the faithfully flat Re-algebra Re^1:=Re… | 5.2.2.1, 5.2.15 3), 5.2.3, 5.2.15 | ABSENT |  | VA3-5 |
| 5.2.17.2 | 3814–3821 | para | ≈ We have an isomorphism H_ét^1⊗ K≅ H_dR^1(A_K/K) taking v_α into t_α_dR, α, and taking ψtil into p_A H_dR^1(A_K… | 5.2.13 1), 5.2.11 | ABSENT |  | VA3-5 |
| 5.2.17.3 | 3822–3827 | para | ≈ From 5.2.17.1-2 we get an isomorphism _5 H_ét^1⊗ Re^1[1/p]≅ M⊗_Re Re^1[1/p] taking v_α into w_α, α, and taking… | 5.2.17.1, 5.1.5, 5.2.8, 5.2.12 | ABSENT |  | VA3-5 |
| 5.2.18 | 3828–3833 | remark | ≈ It is an easy exercise to see that under the identifications H_dR^1(A_K/K)=M⊗_Re K≅ M_0⊗_V_0 Re⊗ K=M_0⊗ K (def… | 5.2.2, 5.2.2.1, 5.2.17.1, 5.2.17.3 | ABSENT |  | VA3-5 |
| 5.2.19 | 3834–3839 | remark | ≈ In applications of 5.1 to the proof of the main results of 6.4, we use only families of G-invariant tensors (v… | 5.1, 6.4 | ABSENT |  | VA3-5 |
| 5.3 | 3840–3844 | step | ≈ (V_0)→N lifting y. |  | ABSENT |  | VA3-5 |
| 5.3.1 | 3845–3895 | para | ≈ Let (,~ ):=(M,)⊗_Re e be obtained by extension of scalars. It is a natural evaluation of the F-crystal defined… | 5.1.2 ; Bo, 20.9; Ti, 3.3.2; Bo, 11.16 | ABSENT |  | VA3-5 |
| 5.3.2 | 3896–3942 | lemma | ≈ The cocharacter μ_m→ G_V lifts to a cocharacter μtil_m→ G_ e. Let _0 be the ideal of e generated by the divide… |  ; SGA3, Vol. 2, p. 48 | ABSENT |  | VA3-5 |
| 5.3.3 | 3943–3956 | para | ≈ Let now μtil_m→ G_ e be a cocharacter lifting μ. It achieves a direct sum decomposition =^1⊕^0 with the proper… |  ; Me; FC, p. 14 | ABSENT |  | VA3-5 |
| 5.3.3.1 | 3957–3971 | lemma | ≈ The morphism ( e)→M associated to (,p_) and its level-N symplectic similitude structures (lifting those of A_1… | 5.2.1, 5.1.2, 4.1.5 ; T | ABSENT |  | VA3-5 |
| 5.3.4 | 3972–4043 | para | ≈ Let e^n be the normalization of e in its field of fractions. The natural surjection e↠ V_0 factors through e^n… | 5.2.1, 5.3.3.1, 5.3.5, 5.3.6, 5.3.7, 4.1, 4.1.1, 5.1.2 ; T; N | ABSENT |  | VA3-5 |
| 5.3.5 | 3983–3988 | para | (5.3.5) step in the unramified-lift construction |  ; N | ABSENT |  | VA3-5 |
| 5.3.6 | 3989–3996 | para | (5.3.6) step |  | ABSENT |  | VA3-5 |
| 5.3.7 | 3997–4002 | para | (5.3.7) step | 4.1, 4.1.1, 5.1.2 | ABSENT |  | VA3-5 |
| 5.3.8 | 4003–4012 | para | (5.3.8) step |  | ABSENT |  | VA3-5 |
| 5.3.9 | 4013–4017 | para | (5.3.9) step |  | ABSENT |  | VA3-5 |
| 5.3.10 | 4018–4025 | para | (5.3.10) step |  | ABSENT |  | VA3-5 |
| 5.3.11 | 4026–4031 | para | (5.3.11) step |  | ABSENT |  | VA3-5 |
| 5.3.12 | 4032–4043 | para | (5.3.12) the lift V0→N of y exists with the tensors (conclusion of 5.3) | 5.2.8, 5.2.12, 5.3.9, 5.2.9, 5.2.2.1, 5.3.2, 5.3.3 | ABSENT |  | VA3-5 |
| 5.4 | 4044–4047 | remark | ≈  |  | - |  | VA3-5 |
| 5.4.1 | 4048–4081 | para | ≈ Let :=V_0[[z_1,,z_e]] be a ring of formal power series with coefficients in V_0, and let _ denote the Frobeniu… |  ; Fa1; Me | ABSENT | Crystalline/* (Witt vectors, PD thickenings, Messing/Dieudonné crystal API) — infrastructure only; the source statement is not formalized | VA3-5 |
| 5.4.2 | 4082–4102 | para | ≈ Let now Spec(_0) be the completion of (M_0,ψ_0) in the origin. We have an isomorphism _0≅ V_0[[z_1,,z_]], with… |  | ABSENT |  | VA3-5 |
| 5.4.3 | 4103–4123 | para | ≈ Let _y be the local ring of y in M, let _y be its completion and let (A_y,p_A_y) be the principally polarized … |  | ABSENT |  | VA3-5 |
| 5.4.4 | 4124–4145 | para | ≈ We consider now the triple (M__0,F^1__0,_0) defined by M__0:=M_0⊗_V_0_0, F^1__0:=F^1⊗_V_0_0 and _0:=g_Sp(φ_0⊗_… |  ; Fa3, Th. 10 | ABSENT |  | VA3-5 |
| 5.4.4.1 | 4146–4165 | para | ≈ If (A_R_0,p__R_0) is the principally polarized abelian scheme over Spec(R_0) obtained from (A_y,p_A_y) through… |  ; Fa3, Th. 10; Fa3, rm. ii) after Th. 10 | ABSENT |  | VA3-5 |
| 5.4.5 | 4166–4174 | para | ≈ The morphism Spec(R_0)@>q_0>>Mbar associated to (A_R_0,p__R_0) and its level-N symplectic similitude structure… | 5.4.4.1, 4.1.5 | ABSENT |  | VA3-5 |
| 5.4.6 | 4175–4189 | para | ≈ The Lie algebra :=(G_V_0) is the Lie subalgebra of :=(GSp(M_0,ψ)) centralizing u_α, α. So ⊗ K_0 is left invari… | 5.3.12 | ABSENT |  | VA3-5 |
| 5.4.7 | 4190–4236 | para | ≈ From 5.4.5 and 5.4.6, we deduce the existence of a commutative diagram of V_0-schemes 1 T_1 &t_0→30 &T_0 | 5.4.5, 5.4.6, 5.3.1 | ABSENT |  | VA3-5 |
| 5.4.8 | 4237–4254 | lemma | Key lemma: the completed local ring map is an isomorphism (formal smoothness of N at y) | 5.4.7 ; Fa3, rm. iii) after Th. 10 | ABSENT |  | VA3-5 |
| 5.5 | 4255–4261 | step | ≈ Let _y^0 be the local ring of y in Nbar. From 5.4.7 and 5.4.8 we deduce that the ring homomorphism n_y^0→:=V_0… | 5.4.7, 5.4.8, 3.4.4, 5.1 | ABSENT |  | VA3-5 |
| 5.5.1 | 4262–4266 | remark | ≈ From 5.5 and 5.4.7 we deduce that we can identify the V_0-valued points of Spec(_y^0) with the V_0-valued poin… | 5.5, 5.4.7 | ABSENT |  | VA3-5 |
| 5.6 | 4267–4270 | remark | ≈  |  | - |  | VA3-5 |
| 5.6.1 | 4271–4278 | cor | N/H0 is the normalization of the closure of Sh/H0 in the Siegel model at finite level |  ; Mu | ABSENT |  | VA3-5 |
| 5.6.2 | 4279–4283 | cor | ≈ The integral canonical model Sh_p(G,X,H) of the triple (G,X,H) is obtained by taking the normalization of the … |  | ABSENT |  | VA3-5 |
| 5.6.3 | 4284–4287 | example | ≈ Using 4.3.11 we recover (for primes p≥ 3) the well known results (cf. [Ko]) concerning the existence of integr… | 4.3.11 ; Ko | ABSENT |  | VA3-5 |
| 5.6.4 | 4288–4297 | remark | ≈ Morally N should be a closed subscheme of M. To see why this should be so, we can move to V_0. We start with t… | 5.4.7, 5.4.8, 5.5.1, 3.4.7, 1.7 ; Ko, Ch. 5; Va2 | ABSENT |  | VA3-5 |
| 5.6.5 | 4298–4359 | remark | ≈ Section 5.3.4 remains true for any V_0-valued point of N. More generally, for any W(k)-valued point of N (with… | 5.3.4 ; N; Va2 | ABSENT |  | VA3-5 |
| 5.6.6 | 4360–4367 | conj | ≈ Let ~ A be an abelian scheme over the ring W(k) of Witt vectors of an algebraically closed field k of characte… |  ; Mi5, 0.1 | - | conjecture of Milne [Mi5] | VA3-5 |
| 5.6.7 | 4368–4371 | remark | ≈ The well known results for integral canonical models of Siegel modular varieties (pertaining to universal prin… | 1.6 ; Va2 | ABSENT |  | VA3-5 |
| 5.6.8 | 4372–4375 | remark | ≈ In [Va2] we will see that in the majority of cases the whole of 5.6.5 remains true without assuming that the (… | 5.6.5 ; Va2 | ABSENT |  | VA3-5 |
| 5.6.9 | 4376–4379 | remark | ≈ We can work out 5.1 with a family of tensors which is Z_p-very well positioned instead of a family of tensors … | 5.1, 4.3.5, 4.3.15, 4.3.15.1, 6.5, 6.6, 4.3.10, 4.3.13 | ABSENT |  | VA3-5 |
| 5.6.10 | 4380–4384 | remark | ≈ We could have worked out the proof of 5.1 working at some finite level, i.e. working with some quotients N/H_0… | 5.1, 5.6.1 ; Va2 | ABSENT |  | VA3-5 |
| 5.7 | 4385–4387 | remark | ≈  |  | - |  | VA3-5 |
| 5.7.1 | 4388–4409 | thm | Practical form: p ≥ 5 and perfect trace/Killing forms ⇒ condition (*) holds | 4.3.10 b), 4.3.13, 3.1.6, 5.1, 4.3.2, 4.1, 4.3.6 2) ; De2, 1.3.7; Bou2, Ch. VIII, 7.3 | ABSENT |  | VA3-5 |
| 5.7.2 | 4410–4417 | notation | ≈ Let _0=_i _i be a product of simple adjoint groups of classical Lie type over a field. Let B(_0):=_i B(_i) whe… |  ; De2, 2.3.4 | ABSENT |  | VA3-5 |
| 5.7.2.1 | 4418–4424 | lemma | ≈ The factor _0, that relates the Killing form K on a split simple Lie algebra over Z[]1B(G_0) of the same Lie t… |  ; De2, 1.3.7; Bou2, Ch. 8, 13; He, formulas (5), (16) and (22) of Ch. 3 8 | ABSENT |  | VA3-5 |
| 5.7.3 | 4425–4434 | remark | ≈ The conditions (in 5.7.1) that p≥ 5 and the above two bilinear forms on (G_Z_(p)^der) are perfect, are equival… | 5.7.1, 2.12 1) | ABSENT |  | VA3-5 |
| 5.7.4 | 4435–4439 | remark | ≈ In 5.7.1 we can use instead of the bilinear form on (G_Z_(p)^der) induced by the trace form on (L), any other … | 5.7.1, 4.3.10.1 1), 5.6.9 | ABSENT |  | VA3-5 |
| 5.7.5 | 4440–4461 | example | ≈ Let l≥ 3 be an integer. Let G:=SO(2,2l-1) be the Q--group whose points in a Q--algebra R are those matrices g … | 5.7.1, 5.7.3, 5.6.2 ; He, p. 518; Sa, p. 458; Va4; Va3 | ABSENT |  | VA3-5 |
| 5.7.6 | 4462–4468 | remark | ≈ For l=10 we get the Shimura variety Sh(G_1,X_1) associated to the moduli space of complex K3 surfaces. For mor… |  ; Va4 | ABSENT |  | VA3-5 |
| 5.8 | 4469–4470 | para | ≈  |  | - |  | VA3-5 |
| 5.8.1 | 4471–4475 | def | Def. good embedding w.r.t. p (hypotheses of 5.1 hold); good lattice | 5.1, 5.7.1 | DEFINED? | IsGoodEmbedding, isGoodEmbedding (Vasiu/Va3RankTwoGoodEmbedding.lean) — GL2 rank-two case proved good; general notion absent | VA3-5 |
| 5.8.2 | 4476–4480 | remark | ≈ If (G,X) defines a Shimura variety of Hodge type, if p is a rational prime such that G is unramified over Q_p,… | 5.1 ; Va1; Va2 | ABSENT |  | VA3-5 |
| 5.8.3 | 4481–4486 | def | ≈ Let f (G,X)↪ (G(W,ψ),S) be an injective map and let p be a prime such that G is unramified over Q_p. A Z_(p)-l… |  | ABSENT |  | VA3-5 |
| 5.8.4 | 4487–4499 | prop | ≈ Let f (G,X)↪ (G(W,ψ),S) be an injective map with G^ad a simple Q--group. Let l be the rank of a simple factor … | 5.7.1, 5.7.3, 5.7.2 ; De2, 2.3.7 b) | ABSENT |  | VA3-5 |
| 5.8.5 | 4500–4504 | remark | ≈ If in 5.8.4 we concentrate in just one Lie type of rank l we can obtain even better estimates than the estimat… | 5.8.4 ; Bou2, Ch. 8, 13 | ABSENT |  | VA3-5 |
| 5.8.6 | 4505–4511 | cor | p ≥ max(5, 2+dim W/2) and a good lattice ⇒ the embedding is good w.r.t. p | 5.8.4, 5.8.5, 4.3.11, 5.6.3 | PROVED? | standardRankTwoCorollary586 (Vasiu/ModularCurveLiteralArithmetic.lean); general VasiuCorollary586 is a Prop input — GL2 rank-two special case only | VA3-5 |
| 5.8.7 | 4512–4520 | cor | ≈ Let f (G,X)↪ (G(W,ψ),S) be an injective map. Then there is N(G,X) effectively computable such that f is a (ver… | 4.3.10 b), 5.8.6 | ABSENT |  | VA3-5 |
| 5.8.8 | 4521–4531 | cor | ≈ We assume that 5.6.5 h) holds. Then the Milne's conjecture (see 5.6.6) is true if the prime p is bigger than m… | 5.6.5 h), 5.6.6, 2.12 3), 5.8.6, 5.8.1, 5.8.3, 5.7.1, 5.7.3 ; Za; Va2 | ABSENT |  | VA3-5 |
| 5.8.9 | 4532–4544 | remark | ≈ If in 5.8.6 to 5.8.8 we concentrate just on one specific type of Shimura varieties, we can obtain much better … | 5.8.6, 5.8.8, 5.8.5, 6.1, 6.2, 6.8, 3.4, 6.3 ; De2; De2, 2.3.10 | ABSENT |  | VA3-5 |
| 6.1 | 4545–4546 | para | ≈  |  | - |  | VA3-6 |
| 6.1.1 | 4547–4551 | para | ≈ Let Sh(G,X) be a Shimura variety of Hodge type and let f (G,X)↪ (G(W,ψ),S) be an injective map. Let p≥ 3 be a … |  | - | setup | VA3-6 |
| 6.1.2* | 4552–4560 | thm | Going up: for a finite map to a quadruple with ICM M, the normalization of M in Sh_{H1}(G1,X1) is an ICM (with EEP), pro-étale over an open-closed part | 6.8 ; Va3 | HYPOTHESIS | preabelian_conditional / tame_going_up (Main.lean, Conditional/GoingUp.lean); GST 8.2.4 interfaces — Prop-level going-up skeleton; proved in source only partially (6.8) | VA3-6 |
| 6.1.2.1 | 4561–4566 | warning | ≈ The results below (as well as 6.1.2) whose numbers have a right *, in the case of Shimura pairs (G,X) of preab… | 6.1.2, 6.4.4, 6.8.5, 6.8, 6.8.0, 6.8.2, 6.8.6 ; Va2; Va3 | - | warning on starred results | VA3-6 |
| 6.2 | 4567–4568 | para | ≈  |  | - |  | VA3-6 |
| 6.2.1 | 4569–4572 | para | ≈ Let f (G,X)→ (G_1,X_1) be a cover such that E(G,X)=E(G_1,X_1) (cf. [MS, 3.4]). Let E:=E(G,X). We consider a ma… | 2.4 ; MS, 3.4 | - | setup: cover with equal reflex fields, kernel torus A | VA3-6 |
| 6.2.2 | 4573–4594 | thm | Going down: ICM M with EEP over V0, (a) p∤Q quasi-projective or (b) good Hodge embedding ⇒ quotient M1 is an ICM and M→M1 pro-étale | 5.6.1, 5.8.1, 5.8.2, 3.2.2 4) ; Mi4, 4.11 and 4.13; Mu1, p. 112 | HYPOTHESIS | downward_descent (RequestProject/Descent.lean): Prop-level, smoothness/EP descent supplied — no Lean citation of Va3 6.2.2 by number; streamlined prop:downward-descent | VA3-6 |
| 6.2.2 A) | 4587–4589 | thm | Proof A): M1 constructed as quotient of M ([Mi4 4.11,4.13], [Mu1]); goal: M→M1 pro-étale and EP | 5.6.1, 5.8.1, 5.8.2 ; Mi4, 4.11 and 4.13; Mu1, p. 112 | ABSENT |  | VA3-6 |
| 6.2.2 B) | 4590–4592 | thm | Proof B): reduce EP of M1 via normalization S0 of S1 and purity to a complete DVR O over V0 | 3.2.2 4) | ABSENT |  | VA3-6 |
| 6.2.2 C) | 4593–4594 | thm | Proof C): key Fact — components of M1_V0 are quotients of components of M_V0 by Q^2-torsion C_p |  | ABSENT |  | VA3-6 |
| 6.2.2 Fact | 4595–4600 | fact | ≈ A connected component of M_1_V_0 is the quotient of a connected component C^0 of M_V_0 by a commutative group … |  ; Mi4, 4.13; De1, 2.4 and 2.5 | ABSENT |  | VA3-6 |
| 6.2.2 Sublemma | 4601–4664 | lemma | Isogeny of Q-tori T1→T2 with kernel T0: torsion bound on the induced map of adelic class groups | 3.2.7, 6.2.3, 3.4.5.1, 5.8.1, 5.8.2, 3.2.7.1, 3.3, 3.3.3 ; Se, 1.3; Mi4, 4.11 and 4.13; Ko2, top of p. 375 and p. 395; Mi4, 4.13; De2, 2.1.12 | ABSENT |  | VA3-6 |
| 6.2.2 D) | 4617–4621 | lemma | Proof D): S0 almost healthy via Néron–Ogg–Shafarevich ([Se 1.3]) |  ; Se, 1.3 | ABSENT |  | VA3-6 |
| 6.2.2 E) | 4622–4628 | lemma | Proof E): case a) (p ∤ Q) via 3.4.5.1 and [Mi4] | 3.4.5.1, 5.8.1, 5.8.2, 3.2.7.1, 3.3, 6.2.3, 3.3.3 ; Mi4, 4.11 and 4.13 | ABSENT |  | VA3-6 |
| 6.2.2 F) | 4629–4648 | lemma | Proof F): case b) via Z_(p)-isogenies, PEL embeddings of A_{pm-1} type (6.6.5.2) | 6.2.3, 6.4.2, 6.6.5.2, 3.2.15, 3.3.1, 4.1, 5.3.11, 5.6.4 ; Ko2, top of p. 375 and p. 395; Mi4, 4.13; De2, 2.1.12; Ko2, Ch. 5; Me, Ch. 4 and 5 | ABSENT |  | VA3-6 |
| 6.2.2 G) | 4649–4664 | lemma | Proof G): avoiding Z_(p)-isogenies via G3 = G2^ad×G_m; Fact on H^1(Gal, Ker q2) 2-torsion | 3.4.5.1, 3.3.1 ; Ko2, Ch. 5 and 7 | ABSENT |  | VA3-6 |
| 6.2.2.1 | 4665–4674 | prop | Inner automorphism g with g^p trivial fixing an F-point fixes a V1-point (p ∤ t(G^ad)); via adjoint Lie σ-crystals | 5.1.2, 2.11.1, 3.4.5.1, 5.4.6, 5.6.4 ; Va2 | ABSENT |  | VA3-6 |
| 6.2.2.1 The key fact is: | 4675–4689 | fact | ≈ g gives birth to an isomorphism g_0 of (_0^nt,φ_0), with g_0^p acting trivially. For checking this let (G_2,X_… | 2.5 | ABSENT |  | VA3-6 |
| 6.2.2.1.1 | 4690–4693 | cor | ≈ We assume G^ad_V_0(V_0)=G^ad_2V_0(V_0) has no element of order p. If g does not act trivially on M_2/H_2^p but… |  | ABSENT |  | VA3-6 |
| 6.2.2.2 | 4694–4704 | cor | No p-torsion in G^ad(V0) ⇒ M2^ad is pro-étale over M2^ad/H^{2ad} |  ; De2, 2.1.7 | ABSENT |  | VA3-6 |
| 6.2.3 | 4705–4715 | lemma | Same G^der and adjoint quadruple: Sh_p(G1,X1,H1) exists with EP iff Sh_p(G2,X2,H2) does; components over O^sh agree | 3.2.7, 3.2.8, 3.2.14, 3.2.15, 3.3.2, 3.2.2 4) ; Mi3, 4.7; Mu1, p. 112 | KNOWN-ISSUE | Va3Lemma623SourceData, Va3Lemma623TransferTheorem (Conditional/Va3ComponentNormalization.lean, Conditional/CorrectedPreabelianTransferSourceData.lean); Va3Lemma623SourceFaithfulTransferTheorem (Conditional/FiniteLevelOfICM.lean) — HYPOTHESIS-level: the transfer is a structure of inputs; its field T (Va3CompactQuotientExtensionPropertyDescent) encodes the false 3.2.3.1 6) descent (docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md §3); proof needs EP only on C_p | VA3-6 |
| 6.2.3.1 | 4716–4719 | remark | Components of Sh_{H1}(G1,X1)_C are Galois covers of components of Sh_{H2}(G2,X2)_C with M-torsion abelian group | 6.2.2, 6.2.3 | ABSENT | used by GST 8.2.3 (2^m-torsion pro-finite Galois covers of components) | VA3-6 |
| 6.2.4 | 4720–4733 | cor | Corollary: from one ICM with EP/EEP to all triples with the same adjoint and isogenous G^der (via 6.2.2, 6.2.3, 3.2.7 10)) | 6.2.2, 6.2.3, 3.2.7 10) | ABSENT |  | VA3-6 |
| 6.2.4.1* | 4734–4780 | cor | ≈ Under the assumptions of 6.2.2 b), any integral canonical model M_3 of a Shimura quadruple (G_3,X_3,H_3,v_3) h… | 6.2.2 b), 3.4.8, 6.2.2, 3.3.2, 2.3, 6.2.3, 5.8.1, 5.8.2 ; Mi4, 4.11 and 4.13; Mi1, 4.13 | ABSENT |  | VA3-6 |
| 6.2.4.2* | 4781–4785 | remark | ≈ What follows is a natural extension of 6.2.2 G) and so provides a variant of the last paragraph of 6.2.4.1; so… | 6.2.2 G), 6.2.4.1, 2.3.5.2 | ABSENT |  | VA3-6 |
| 6.2.5 | 4786–4789 | remark | ≈ There are examples of almost healthy normal schemes which are not noetherian. Such examples can be constructed… |  | ABSENT |  | VA3-6 |
| 6.2.6 | 4790–4803 | remark | ≈ 1) There are variants for 6.2.2, 6.2.3 and 6.2.4 (which might be useful in the case of Shimura varieties of sp… | 6.2.2, 6.2.3, 6.2.4, 6.1.2, 3.2.4, 6.4.1 ; Va5 | - |  | VA3-6 |
| 6.2.7 | 4804–4807 | warning | ≈ Any attempt to try to prove 6.1.2 directly (using arguments similar to the ones in 3.4.5.1 and 6.2.2) is meani… | 6.1.2, 3.4.5.1, 6.2.2, 3.2.11, 6.8 | - | warning: direct DVR approach to 6.1.2 is meaningless | VA3-6 |
| 6.2.7 Example 1 | 4808–4812 | example | ≈ Let Y:=V_0[x][]11-px^2, and let Y_1:=Y[y]/(y^2+2pxy+p). So Spec(Y_1) is a finite cover of Spec(Y), which becom… |  | ABSENT | explicit non-étale finite cover étale after inverting p | VA3-6 |
| 6.2.7 Example 2 | 4813–4818 | example | ≈ Let Y:=V_0[x][]1p^p-1(1-x)^p-1-x^p(p-1)^p-1 and let Y_1:=Y[y]/(y^p+pxy+p(1-x)). The situation is as above. The… |  | ABSENT |  | VA3-6 |
| 6.3 | 4819–4821 | para | ≈ We use the notations pertaining to conjugates of Shimura varieties used in [Mi1, p. 335-356]. Let (G,X,H,v) be… |  ; Mi1, p. 335-356 | - |  | VA3-6 |
| 6.3.1 | 4822–4832 | lemma | Conjugates τM of an ICM are ICMs of the conjugate quadruple |  ; Mi1, Ch. 2, 4.2 b) and 5.5 b) | ABSENT |  | VA3-6 |
| 6.4 | 4833–4834 | para | ≈  |  | - |  | VA3-7 |
| 6.4.1* | 4835–4846 | thm | MAIN: preabelian type, p ≥ 5, G unramified ⇒ Sh_p(G,X) exists, has EP, pro-étale over a quasi-projective smooth scheme | 6.4.2, 3.2.7 3), 3.2.7 2), 5.8.2, 5.8.1, 5.6.2, 6.1.2, 6.2.3 ; Mu, p. 139; Mu, p. 112 | HYPOTHESIS | TargetMSourceFaithfulInput, targetMSpine_sourceFaithful (Vasiu/TargetMSourceFaithful.lean); GL2: modular_targetMSpine_sourceFaithful (Vasiu/ModularFullPrimeToPICM.lean) — Target M: conclusion assembled from a supplied FullPrimeToPICM; GL2 tower built but ModularLevelwiseExtension and the generic identification are open hypotheses | VA3-7 |
| 6.4.1.1 | 4847–4856 | remark | ≈ From 6.4.1 we deduce that any integral canonical model of a quadruple (G,X,H,v) of preabelian type, with (v,6)… | 6.4.1, 6.8 ; FC; FC, iv) of 10.1, p. 88; Mi4, 2.17 | ABSENT |  | VA3-7 |
| 6.4.2 | 4857–4862 | thm | Adjoint abelian type, p ≥ 5 unramified ⇒ Hodge-type cover with good embedding and same adjoint (Z_(p)-Deligne) | 6.5, 6.6 | ABSENT |  | VA3-7 |
| 6.4.2.1* | 4863–4870 | cor | ≈ Any integral canonical model M of a Shimura quadruple (G,X,H,v) of preabelian type, with (v,6)=1, is a quasi-s… | 6.4.1, 6.4.2, 6.2.4.1, 6.1.2, 3.4.8.1 | ABSENT |  | VA3-7 |
| 6.4.2.2* | 4871–4876 | cor | ≈ If in 6.4.2.1 above there is a quadruple (G_1,X_1,H_1,v_1) having the same adjoint quadruple as (G,X,H,v), adm… | 6.4.2.1, 6.2.2 b), 6.2.3, 6.1.2, 6.4.1, 6.2.2 D), 5.6.7, 3.2.7 4) | ABSENT |  | VA3-7 |
| 6.4.3 | 4877–4880 | para | ≈ Let (G,X) define a Shimura variety of preabelian type. Let S be the set of primes whose elements are 2, the pr… | 3.2.7, 5.1 ; Ti, p. 55 | - |  | VA3-7 |
| 6.4.4* | 4881–4911 | thm | Quotients by H_S over O_(S): existence of integral models over localizations at sets of primes | 6.4.2.1, 3.4.7, 2.4.0, 6.2.4.1, 6.1.2, 3.2.14, 3.2.15, 6.2.2 ; MS, 3.4 | ABSENT |  | VA3-7 |
| 6.4.5 | 4912–4934 | lemma | Finite maps of triples with ICMs induce pro-étale maps after suitable quotients | 6.2.3, 3.2.7, 6.2.2, 3.2.3.2 b), 6.4.2.2, 3.4.5.2, 3.2.2 4), 3.2.3.1 ; Mi3, 4.7; Mi4, 4.13 | ABSENT |  | VA3-7 |
| 6.4.5.1* | 4935–4940 | cor | ≈ Let f (G_1,X_1,H_1,v_1)→ (G_2,X_2,H_2,v_2) be a finite map between two quadruples of preabelian type. We assum… | 3.2.7 | ABSENT |  | VA3-7 |
| 6.4.6 | 4941–4985 | remark | ≈ 1)* If (Y,U) is an extensible pair with Y a healthy regular scheme over Spec(Z[]1_q q, then any morphism U(H_S… | 6.7, 6.4.4, 3.2.3.1, 2.3, 3.1.2.2 2), 6.7.2, 6.4.5, 6.4.5.1 ; Va6; Ti, p. 47; Mu1, p. 207 | ABSENT |  | VA3-7 |
| 6.4.7 | 4986–4988 | remark | ≈ If (G,X) is the pair (G_1,X_1) of 5.7.5 for l=10, then different open subschemes of the schemes M(H_S)× O_(S)[… | 5.7.5 ; Va6 | ABSENT |  | VA3-7 |
| 6.4.8 | 4989–4992 | remark | ≈ For the p=2 and p=3 theory of Shimura varieties of preabelian type see [Va5] and [Va2]. In [Va2] we prove that… | 6.4.1, 6.4.2, 6.4.3 ; Va5; Va2 | - |  | VA3-7 |
| 6.4.9* | 4993–4998 | remark | ≈ We do not know if all integral canonical models whose existence is guaranteed by 6.4.1 do have the EEP (cf. 3.… | 6.4.1, 3.2.2 4), 6.1, 6.2, 6.2.2, 6.4.4, 6.4.6, 3.2.12 | - |  | VA3-7 |
| 6.4.10* | 4999–5002 | criterion | Criterion recognizing an ICM among normal integral models (v,6)=1 |  | ABSENT |  | VA3-7 |
| 6.4.11 | 5003–5007 | step | ≈ In this section we assume that the pair (G,X) of 6.4.3 is of compact type and that the expectation of 6.4.1.1 … | 6.4.3, 6.4.1.1 2), 6.4.4 | ABSENT |  | VA3-7 |
| 6.4.11 A. Corollary | 5008–5014 | cor | ≈ Sh_H_S× H^S(G,X) has good reduction with respect to any prime v of E(G,X) not dividing a prime of S. A similar… |  | ABSENT |  | VA3-7 |
| 6.4.11 B | 5015–5023 | cor | ≈ The scheme C^g is naturally defined over a finite field extension E(C^g) of E(G,X) unramified outside S, and i… | 6.4.6 1), 3.2.2 1) ; Hart, 11.3, p. 279 | ABSENT |  | VA3-7 |
| 6.4.11 Theorem | 5024–5031 | thm | ≈ An integral model of (G,X,H,v) over O_(v) is the integral canonical model of (G,X,H,v) iff it is a smooth prop… |  | ABSENT |  | VA3-7 |
| 6.5 | 5032–5034 | proof | ≈  | 6.4.2 | - |  | VA3-7 |
| 6.5.1 | 5035–5052 | para | ≈ First we show that to prove 6.4.2 it is enough to treat the case when G is a Q--simple group. To check this le… | 6.4.2, 2.5, 4.3.17, 3.1.3 ; De2, 2.3.8; De2, 2.3.4; De2, 2.3.10 | ABSENT |  | VA3-7 |
| 6.5.1.1 | 5053–5109 | thm | Construction of Hodge-type (G1,X1) with good embedding for a CM extension K/F unramified at p | 6.6.5, 6.5, 2.5.1, 6.6.5 d), 6.7.2, 5.7.4, 5.6.9, 5.7.2 ; De2, 2.3.9; De2, 2.3; De2, 2.3.10; De2, 2.3.3 and end of 2.3.10; De2, 2.3.3 | ABSENT |  | VA3-7 |
| 6.6 | 5110–5113 | proof | ≈ We continue to use the same notations as in 6.5. We present two proofs of the general case of 6.4.2: the first… | 6.4.2, 6.5.1.1, 6.5, 6.6.3, 6.6.2, 6.6.5 | - |  | VA3-7 |
| 6.6.1 | 5114–5116 | notation | ≈ For any totally real number field F_1 F, we denote by Sh^F_1(G,X) the adjoint Shimura variety defined by the p… |  | ABSENT |  | VA3-7 |
| 6.6.2 | 5117–5170 | prop | Chain of injective maps (G4,X4)↪(G0,X0)↪(G1,X1)↪GSp with properties a)–f) (general case of 6.4.2) | 4.3.16, 6.5.1.1, 6.6.5, 1.7 ; De2, 2.3.10; De2, 2.3.13; Va5; Va2 | ABSENT |  | VA3-7 |
| 6.6.3 | 5171–5176 | remark | ≈ Property 6.6.2 a) implies that G_4 and G^1 are unramified over Q_p. From 5.7.1 and 6.6.2 f) and g) we deduce t… | 6.6.2 a), 5.7.1, 6.6.2 f), 4.3.14, 6.6.2 d), 4.3.16, 6.6.2, 6.4.2 | ABSENT |  | VA3-7 |
| 6.6.4 | 5177–5182 | example | ≈ Let l≥ 3 be an integer. Let Sh(G_i,X_i), i=0,1, be two adjoint Shimura varieties showing up in 5.7.5, with G_i… | 5.7.5, 6.6.2, 4.3.14, 5.1, 6.2.2 | ABSENT |  | VA3-7 |
| 6.6.5 | 5183–5250 | proof | ≈ -version of [De2, 2.3.10]. Here we present the second part of the proof of 6.5.1.1. Let T be a maximal torus (… | 6.5.1.1, 3.1.4, 3.1.3, 6.6.2 e), 5.7.5 ; De2, 2.3.10; Ha, 5.5.3; De2; Mi3, 1.21 | ABSENT |  | VA3-7 |
| 6.6.5.1 | 5251–5278 | para | ≈ We now come back to i) to vi) of the proof of 6.5.1.1. All the above part of 6.6.5 had just the role of making… | 6.5.1.1, 6.6.5, 6.5.1.1 i), 6.5.1.1 iv), 4.3.10 b), 4.3.6 2), 4.3.13, 4.3.16 ; De2, 2.3.12; De2, 2.3.13; De1, 3.7; De2, 2.3.10 | ABSENT |  | VA3-7 |
| 6.6.5.2 | 5279–5303 | para | ≈ ^1 1This section is added to this corrected version; it has been entirely incorporated in ``The Mumford--Tate … | 4.3.1, 4.3.11, 6.5.1.1, 3.1.6, 6.6.5 ; Ko, Ch. 5 | ABSENT |  | VA3-7 |
| 6.6.5.2.1 | 5304–5308 | remark | ≈ In 6.5.1.1 and Case 1 of 6.6.5.1, as above we can ``get rid" of K for the D_2l+1^R type. But this is not true … | 6.5.1.1, 6.6.5.1 | ABSENT |  | VA3-7 |
| 6.6.6 | 5309–5313 | remark | ≈ Except 6.5.1.1 vi), 6.6.3 and 6.6.4, everything else in 6.5 and 6.6 remains valid for p=3 (but working with B(… | 6.5.1.1, 6.6.3, 6.6.4, 6.5, 6.6 ; Va5 | ABSENT |  | VA3-7 |
| 6.7 | 5314–5317 | remark | ≈ See 2.11.1 for the meaning of (*)'s. | 6.4.6, 2.11.1 | ABSENT |  | VA3-7 |
| 6.7.1 | 5318–5325 | remark | ≈ In 6.5.1.1 we can choose the number field K and the Shimura pair (G_1,X_1) such that (G)∖2=(G_1)∖2. This is a … | 6.5.1.1, 6.5.1 b), 6.5.1.1 iii), 6.4.2 | ABSENT |  | VA3-7 |
| 6.7.2 | 5326–5337 | lemma | ≈ For any Shimura variety of Hodge type Sh(G,X) there is an injective map f (G,X)↪ (GSp(W,ψ),S) such that for an… | 2.5, 3.1.2.2 2), 6.6.5 | ABSENT |  | VA3-7 |
| 6.7.3* | 5338–5342 | para | ≈ Now we are ready to prove rm. 1) of 6.4.6. We use the notations of 6.4.3 and 6.4.4. We assume that 6.4.1 and 6… | 6.4.6, 6.4.3, 6.4.4, 6.4.1, 6.4.2, 6.4.8, 6.4.2.1, 6.4.5.1 | ABSENT |  | VA3-7 |
| 6.8 | 5343–5346 | proof | ≈ Here we present the proof of 6.1.2 as far as the tools presented in the present paper allow. For the last part… | 6.1.2, 6.1 ; Va2; Va3 | - |  | VA3-7 |
| 6.8.0 | 5347–5354 | para | Reduction of 6.1.2 to covers with G1^der simply connected, G^ad Q-simple, D_l^H type; N = normalization of M | 3.2.7, 6.2.3, 6.4.1, 6.4.2, 3.2.8, 5.6.1, 6.2.3.1 ; Va2; Va3; De2, 2.3.10; De1, 2.4 and 2.5 | ABSENT |  | VA3-7 |
| 6.8.0 Fact | 5355–5358 | fact | Components of Sh_H(G,X)_{K0} are quotients of components of Sh_{H1}(G1,X1)_{K0} by 16-torsion pro-finite abelian groups |  | ABSENT |  | VA3-7 |
| 6.8.1 | 5359–5371 | lemma | If every component of M′_F receives an F-point from a V0-point of N, then N is pro-étale over M′ (no ramified quadratic cover with a section) | 3.4.5.1 | PROVED? | sectioned_quadratic_normalization_isEtale (Verified/SectionedQuadraticEtale.lean), local_kummer_going_up (Verified/LocalGoingUp.lean); global: gst_preabelian_finiteLevel_sourceDerived (Conditional/GSTFiniteLevelFromWittDensity.lean) — local commutative-algebra core proved; scheme-level "N pro-étale over M′" only with purity, component-lifting geometry, two-group tower and descent package as inputs | VA3-7 |
| 6.8.2 | 5372–5384 | criterion | Hypothesis of 6.8.1 holds if a) M has smooth compactifications or b) reductions of special points are dense | 6.8.1, 2.10, 3.2.11, 3.3.2, 2.7, 2.8, 1.8, 1.6.1 ; Mi4, 4.12; Va2; Va3 | PROVED? | wittLift_meets_minimalPrimeComponent (Conditional/GSTFiniteLevelFromWittDensity.lean) — criterion b) only, and only the topological step (dense set meets each component); density itself is an input | VA3-7 |
| 6.8.3 | 5385–5388 | cor | If G_R^ad has compact factors, 6.1.2 holds | 6.1.2 | ABSENT |  | VA3-7 |
| 6.8.4 | 5389–5394 | remark | ≈ The condition 6.8.2 a) can be replaced by the condition that the connected components of M_k(v) are permuted t… | 6.8.2 a), 3.3.2, 6.4.4 ; Har; Va3 | ABSENT |  | VA3-7 |
| 6.8.5 | 5395–5398 | fact | 6.1.2 holds for p > N(G1,X1) | 6.1.2 | ABSENT |  | VA3-7 |
| 6.8.6 | 5399–5413 | step | Remaining cases of 6.1.2: non-compact D_l^H types (completed by GST 8.2.4) | 6.1.2, 6.8.3, 2.5, 6.6.5, 6.8.2 b), 1.6, 1.6.1, 6.6.2 ; De2, 2.3.13; Ko, Ch. 5; Zi, p. 107; Va2; Va3 | ABSENT |  | VA3-7 |

## ST / GST (`GST_src/ST.tex`)

| id | lines | kind | paraphrase | cites (internal; external) | Lean status | Lean / note | chunk |
|---|---|---|---|---|---|---|---|
| 1.1 | 348–386 | section | ≈ Classical Serre--Tate ordinary theory: 1.1. Classical Serre--Tate ordinary theory Let p∈N be a prime. Let k be… | 2.4.4 ; Il, Thm. 4.8; Me; Ka2, 1.4.1; Ka1; Ka3 | - | section heading/overview | ST-1 |
| 1.2 | 387–392 | section | ≈ Translation of the classical theory into our language: 1.2. Translation of the classical theory into our langu… | 1.2.1, 1.2.2, 1.2.7, 1.1, 1.3 ; Fo1, Ch. III, Prop. 6.1 iii) | - | section heading/overview | ST-1 |
| 1.2.1 | 393–406 | para | ≈ Lifts: Each lift of D to a p-divisible group D_W(k) over W(k) defines naturally a direct summand F^1 of M whic… |  ; Me; BBM; Fo1, Ch. IV, Prop. 1.6 | ABSENT |  | ST-1 |
| 1.2.2 | 407–421 | para | ≈ End's of Dieudonné modules: One can easily translate the theory of ordinary p-divisible groups over k recalled… | 1.1 | ABSENT |  | ST-1 |
| 1.2.3 | 422–432 | remark | ≈ Characterisation of p-torsion subgroup schemes in terms of (End: _k(M),). For g∈ GL_M(W(k)), let g^ad be its i… |  | ABSENT |  | ST-1 |
| 1.2.4 | 433–443 | para | ≈ New p-divisible groups via Lie algebras: Until Section 1.3 we will work over an arbitray perfect field k of ch… | 1.3 | ABSENT |  | ST-1 |
| 1.2.5 | 444–465 | remark | ≈ Deformation theory revisited: Let R:=W(k)[[x_1,,x_d(r-d)]]. Let _R be the Frobenius lift of R that is compatib… | 2.4.4, 1.2.4, 5.3.3, 1.1 ; Fa2, Thm. 10 | ABSENT |  | ST-1 |
| 1.2.6 | 466–470 | para | ≈ Sums of lifts: Let z_3 be the addition of two Spf(W(k))-valued points z_1 and z_2 of the formal scheme defined… | 1.2.5, 1.2.1, 9.5.1, 1.1 | ABSENT |  | ST-1 |
| 1.2.7 | 471–474 | para | ≈ Duality of language: positive versus negative: The trace form on End_W(k)(M) gives birth via restriction to a … | 1.2.1, 1.2.4, 1.2.5 | ABSENT |  | ST-1 |
| 1.3 | 475–476 | section | ≈ Generalized language: 1.3. Generalized language |  | - | section heading/overview | ST-1 |
| 1.3.1 | 477–492 | para | ≈ Goal: The goal of the monograph is to generalize results recalled in Section 1.1 about ordinary p-divisible gr… | 1.1, 1.5, 1.6, 1.7, 1.8, 1.3, 1.9, 1.10 ; Fa2, 7; Zi2 | ABSENT |  | ST-1 |
| 1.3.2 | 493–516 | def | ≈ Basic definition: A Shimura filtered p-divisible object over k in the range [a,b] is a quadruple (M,(F^i(M))_i… |  ; Pi; La; Wi; FL; Fa1 | ABSENT |  | ST-1 |
| 1.3.3 | 517–526 | para | ≈ Parabolic subgroup schemes: Let F^0(Lie(G)):=~ F^0(Lie(G))⊕~ F^1(Lie(G)).Let P be the normalizer of (F^i(M))_i… | 2.5.3, 2.6.1, 2.6.2 | ABSENT |  | ST-1 |
| 1.3.4 | 527–537 | remark | ≈ A new Hasse--Witt invariant: We consider the product decomposition G^ad_k=_i∈ I G_i,k of G^ad_k into simple, a… | 2.4.3 ; Ti1, Subsubsect. 3.1.2; DG, Vol. III, Exp. XXIV, Prop. 1.21 | ABSENT |  | ST-1 |
| 1.3.5 | 538–545 | para | ≈ Two different notions of ordinariness and canonical lifts: We say (M,(F^i(M))_i∈ S(a,b),φ,G) is a U-canonical … | 1.1 | ABSENT |  | ST-1 |
| 1.3.6 | 546–549 | def | ≈ Definitions: (a) By an endomorphism of (M,(F^i(M))_i∈ S(a,b),φ,G) (resp. of (M,φ,G)) we mean an element e∈ F^0… |  | ABSENT |  | ST-1 |
| 1.3.7 | 550–553 | remark | ≈ Characterization of U-canonical lifts in terms of endomorphisms: We have L_G^0(φ)_B(k) P_B(k) if and only if w… |  ; Bo, Ch. II, Sect. 7.1 | ABSENT |  | ST-1 |
| 1.3.8 | 554–563 | def | ≈ Definitions: Let ~ M be a free W(k)-module of finite rank d_~ M. Let (F^i(~ M))_i∈ S(a,b) be a decreasing and … |  | ABSENT |  | ST-1 |
| 1.4 | 564–567 | section | ≈ Main results on Shimura p-divisible objects: 1.4. Main results on Shimura p-divisible objects In this Section … |  | - | section heading/overview | ST-1 |
| 1.4.1 | 568–577 | thm | U-ordinariness ⇔ conditions on g∈G(W(k)) (Shimura p-divisible objects) |  | ABSENT |  | ST-1 |
| 1.4.2 | 578–579 | thm | ≈ Theorem: We assume that G is quasi-split i.e., it has a Borel subgroup scheme (for instance, this holds if eit… | 1.4.1, 1.4.4 | ABSENT |  | ST-1 |
| 1.4.3 | 580–595 | thm | Four equivalent characterizations (U-ordinary / Sh-ordinary / Newton polygon / ...) |  | ABSENT |  | ST-1 |
| 1.4.4 | 596–601 | thm | ≈ Theorem: Let g^ad∈ G^ad(k) be the image of an element g∈ G(W(k)). We assume that (M,φ,G) is Sh-ordinary and th… | 1.4.1 | ABSENT |  | ST-1 |
| 1.4.5 | 602–605 | cor | ≈ Corollary: There exists an open, Zariski dense subscheme U of G^ad_k such that for each perfect field ~ k that… | 1.3.2, 1.1, 1.3.7, 1.4.1, 1.4.4 | ABSENT |  | ST-1 |
| 1.4.6 | 606–619 | example | ≈ Example: We assume that there exists a direct sum decomposition M=M_0⊕ M_1⊕ M_2 with the property that there e… | 3.3, 3.7.1 | ABSENT |  | ST-1 |
| 1.4.7 | 620–623 | remark | ≈ Remark: Example 1.4.6 points out that the limitations of Theorem 1.4.2 are of apparent nature: always one can … | 1.4.6, 1.4.2, 1.4.1, 1.4.4, 1.3, 1.4 | ABSENT |  | ST-1 |
| 1.5 | 624–631 | section | ≈ Standard Hodge situations: 1.5. Standard Hodge situations We use the standard terminology of [De5] of Hodge cy… |  ; De5; De2; De3; Mi1; Mi2 | - | section heading/overview | ST-1 |
| 1.5.1 | 632–693 | notation | ≈ Basic notations: We start with an injective map of Shimura pairs f:(G_Q,X)↪ (GSp(W,ψ),S). The pair (W,ψ) is a … |  ; De3, Cor. 1.1.17; Mi2, Cor. 4.7 (a); Va3, Defs. 3.2.3 6) and 3.2.6; Mi1, 2; Mi2 | ABSENT |  | ST-1 |
| 1.5.2 | 694–715 | para | ≈ The abstract Shimura F-crystal: The isomorphism L~→ L^* induced by ψ allows us to identify G_Z_p with a closed… | 2.3.8 ; Mi2, Cor. 4.7 (b) | ABSENT |  | ST-1 |
| 1.5.3 | 716–725 | def | Def. standard Hodge situation (f,L,v): N regular formally smooth integral model with the EP, etc. |  | HYPOTHESIS? | GSTProEtaleSystemData.lowerRegularFormallySmooth (Conditional/GSTProEtaleAndDnHApplication.lean), a bare Prop — standard Hodge situation not defined in Lean | ST-1 |
| 1.5.4 | 726–727 | para | ≈ Shimura F-crystals attached to points of N(k): We assume that (f,L,v) is a standard Hodge situation and we use… | 1.5.3, 6.2.7 | ABSENT |  | ST-1 |
| 1.5.5 | 728–731 | remark | ≈ Remarks: (a) If the condition 1.5.3 (a) holds, then N is an integral canonical model of (G_Q,X,H_p,v) (cf. [Va… | 1.5.3 ; Va3, Cor. 3.4.4; Va6, Appendix; Va3, Subsects. 6.5 and 6.6; Va3, Thm. 5.1, Rm. 5.8.2, and Cor. 5.8.6; Va8 | ABSENT |  | ST-1 |
| 1.5.6 | 732–743 | para | ≈ Shimura types: We review few things on Shimura types. Let (G^ad_Q,X^ad) be the adjoint Shimura pair of (G_Q,X)… | 1.4.1, 1.4.4, 1.4 ; Sa; De3; Se1; Pi2, Table 4.2; Bou3, pp. 127--129 | ABSENT |  | ST-1 |
| 1.6 | 744–751 | section | ≈ Main results on standard Hodge situations: 1.6. Main results on standard Hodge situations Let (f,L,v) be a sta… | 1.5, 1.5.3, 1.5.2, 1.3.3 | - | section heading/overview | ST-1 |
| 1.6.1 | 752–769 | thm | Open dense G(A_f^(p))-invariant Sh-ordinary locus O ⊂ N_{k(v)}, four equivalent characterizations |  | HYPOTHESIS | GSTCanonicalLiftDensityData.ordinaryLocus/ordinaryLocusDense/canonicalLift (Conditional/GSTCanonicalLiftDensitySupplier.lean) — density of the Sh-ordinary locus and canonical lifts are fields | ST-1 |
| 1.6.2 | 770–773 | thm | Points with Sh-ordinary F-crystal have a unique Sh-canonical lift |  | ABSENT |  | ST-1 |
| 1.6.3 | 774–785 | thm | Sh-canonical lifts over W(F): (a) CM abelian varieties, (b)-(d) further properties | 6.5.5 | HYPOTHESIS | GSTCanonicalLiftDensityData.canonicalLift_hasCM (Conditional/GSTCanonicalLiftDensitySupplier.lean) — only part (a) (CM of canonical lifts) appears, as a field | ST-1 |
| 1.6.4 | 786–787 | def | ≈ Definitions: We call every point y(k) as in Theorem 1.6.2 as a U-ordinary point (of either N_k(v) or N). We ca… | 1.6.2 | ABSENT |  | ST-1 |
| 1.6.5 | 788–789 | para | ≈ On I: _0. We can have I_0≥ 2 only if there exists a simple factor (~ G_Q,~ X) of (G^ad_Q,X^ad) that is either … | 3.4.7, 3.6.3, 9.5.2 | ABSENT |  | ST-1 |
| 1.6.6 | 790–791 | para | ≈ On W: . Condition W for z_0 pertains to certain Bruhat decompositions (see Subsection 6.5.5) and it is easy to… | 6.5.5, 1.6.3, 9.6.4 | ABSENT |  | ST-1 |
| 1.7 | 792–810 | section | ≈ On applications: 1.7. On applications Different examples, complements, and applications of Theorems 1.6.1 to 1… | 1.6.1, 1.6.3, 7.2, 7.2.2, 8.2, 8.2.4, 9.1, 9.2 ; Va3, Lem. 6.8.1 and Criteria 6.8.2; Va3, Thm. 6.1.2*; Fa2, 7; Va8; No | - | section heading/overview | ST-2 |
| 1.8 | 811–819 | section | ≈ Extra literature: 1.8. Extra literature The FSHW maps were introduced in [Va1, Subsubsect. 5.5.4] following a … | 1.2.3, 1.4.4, 3.5.1, 1.1, 1.3, 4.3.3, 4.3.5, 7.5 ; Va1, Subsubsect. 5.5.4; Va1, Subsect. 5.5 and 5.6; Va3, Subsects. 1.6 and 1.6.2; Va3; Va4 | - | section heading/overview | ST-2 |
| 1.9 | 820–833 | section | ≈ Our main motivation: 1.9. Our main motivation The generalized Serre--Tate theories of Sections 1.4 and 1.6 wil… | 1.4, 1.6, 1.6.3, 4.3.1, 6.2.8, 7.4.1, 8.1, 9.6.5 ; De1; FC, Ch. VII, 4; No; LR; Mi1 | - | section heading/overview | ST-2 |
| 1.10 | 834–873 | section | ≈ More on organization: 1.10. More on organization In Chapter 2 we include preliminaries on reductive group sche… | 3.1, 3.2, 1.4.1, 1.4.2, 3.3, 3.8, 4.1, 4.2 ; Va3, Subsect. 5.4; Va4; Ti2; BBM; BM | - | section heading/overview | ST-2 |
| 2.1 | 874–892 | section | ≈ Standard notations for the abstract theory: 2.1. Standard notations for the abstract theory We emphasize that … | 1.3, 1.5, 1.3.2 | - | section heading/overview | ST-2 |
| 2.2 | 893–903 | section | ≈ Descending slope filtration Lemma: 2.2. Descending slope filtration Lemma Let (M,φ_1) and (M,φ_2) be two F-cry… |  ; Ka2, 1.4.4 | - | section heading/overview | ST-2 |
| 2.2.1 | 904–907 | cor | ≈ Corollary: Let (M,φ_1,G) and (M,φ_2,G) be two Shimura p-divisible objects over k with the property that for ea… | 2.2 | ABSENT |  | ST-2 |
| 2.3 | 908–911 | section | ≈ Elementary properties of reductive group schemes: 2.3. Elementary properties of reductive group schemes We rev… |  | - | section heading/overview | ST-2 |
| 2.3.1 | 912–922 | para | ≈ Parabolic subgroups over a field: Until Lemma 2.3.6 let P_1 and P_2 be two parabolic subgroups of a reductive … | 2.3.6 ; Bo, Ch. IV, Thm. 11.16; Bo; Bo, Ch. IV, Prop. 14.22 (i); Bo, Ch. IV, Prop. 14.22 (iii); Bo, Ch. V, Thm. 20.9 (iii) | ABSENT |  | ST-2 |
| 2.3.2 | 923–926 | fact | ≈ Fact: Let P_3 be a subgroup scheme of H that contains P_1. If Lie(P_1)=Lie(P_3), then we have P_1=P_3. Proof: … |  | ABSENT |  | ST-2 |
| 2.3.3 | 927–940 | prop | ≈ Proposition: The following four statements are equivalent: (a) we have P_1 P_2; (b) we have Lie(P_1)⊂eq Lie(P_… |  ; Bo, Ch. IV, Prop. 14.22 (ii); DG, Vol. III, Exp. XXVI, Prop. 1.4; DG, Vol. III, Exp. XXII, Prop. 5.4.5 (ii); DG, Vol. III, Exp. XXVI, Prop. 1.12 (i) | ABSENT |  | ST-2 |
| 2.3.4 | 941–944 | lemma | ≈ Lemma: If h∈ H(L) normalizes either Lie(P_1) or Lie(U_1), then h∈ P_1(L). Proof: We have hP_1h^-1=P_1, cf. Pro… | 2.3.3 | ABSENT |  | ST-2 |
| 2.3.5 | 945–950 | lemma | ≈ Lemma: We assume that H is adjoint and absolutely simple and that U_1 is commutative and non-trivial. If h∈ H(… | 2.3.4, 2.3.3 | ABSENT |  | ST-2 |
| 2.3.6 | 951–954 | lemma | ≈ Lemma: Let H be a reductive group scheme over a flat, affine, reduced Z--scheme Z. Let F_1 and F_2 be two smoo… |  ; Bo, Ch. II, Sect. 7.1 | ABSENT |  | ST-2 |
| 2.3.7 | 955–958 | lemma | ≈ Descent Lemma for groups: Let Q↪ L↪ K be field extensions. Let H be a reductive group over L. Let F_1 be a con… | 2.3.6 ; BLR, Ch. 6, Sect. 2.1, Thm. 6 | ABSENT |  | ST-2 |
| 2.3.8 | 959–988 | para | ≈ On reductive group schemes over W(k): Let H be a reductive group scheme over W(k). We say H or H_k is quasi-sp… | 2.3.6, 2.3.1 ; DG, Vol. III, Exp. XXVI, Cor. 3.5; Bo, Ch. V, Thm. 18.2 (i); DG, Vol. II, Exp. XII, Cor. 1.10; DG, Vol. I, Exp. VI_B, Rm. 11.11.1; Ja, Part I, 2.11 | ABSENT |  | ST-2 |
| 2.3.9 | 989–992 | lemma | ≈ Lemma: Let V be a discrete valuation ring. Let K be the field of fractions of V. Let l:G_1→~ G_1 be a homomorp… | 2.3.5 ; DG, Vol. I, Exp. VI_B, Rm. 11.11.1; Ja, Part I, 2.11; Gr1, Thm. (8.12.6) | ABSENT |  | ST-2 |
| 2.3.10 | 993–996 | lemma | ≈ Lemma: Let V be a complete discrete valuation ring which is of mixed characteristic (0,p) and whose residue fi… | 2.3.9 ; Ti2, Subsubsect. 3.8.1; Va3, Prop. 3.1.2.1 a) | ABSENT |  | ST-2 |
| 2.3.11 | 997–1000 | lemma | ≈ Lemma: Let G be a split, simply connected group scheme over Z whose adjoint is absolutely simple and of classi… |  ; Hu, Ch. VII, Subsect. 27.1; Bou3, Ch. VIII, 7.3, Prop. 6; Ja, Part I, 10.9 | ABSENT |  | ST-2 |
| 2.3.12 | 1001–1004 | fact | ≈ Fact: Let T be a torus over W(k). Let T_0,B(k) be a subtorus of T_B(k). Then the Zariski closure T_0 of T_0,B(… |  | ABSENT |  | ST-2 |
| 2.3.13 | 1005–1006 | para | ≈ A review on centralizers: Let H be a reductive group scheme over either a field or over W(k). Then the central… |  ; DG, Vol. III, Exp. XIX, Sect. 2.8; DG, Vol. III, Exp. XXVI, Cor. 1.13 | ABSENT |  | ST-2 |
| 2.4 | 1007–1014 | section | ≈ Natural Z_p structures and applications: 2.4. Natural Z_p structures and applications Let (M,φ,G) and μ:G_m→ G… | 2.1, 1.3.2 | - | section heading/overview | ST-2 |
| 2.4.1 | 1015–1018 | lemma | ≈ Lemma: We assume that k=k. Let H be a smooth (resp. reductive), closed subgroup scheme of GL_M whose Lie algeb… | 2.3.7 | ABSENT |  | ST-2 |
| 2.4.2 | 1019–1020 | example | ≈ Example: We assume that k=k. By applying Lemma 2.4.1 to G, we get that G is the pull back to W(k) of a unique … | 2.4.1 | ABSENT |  | ST-2 |
| 2.4.3 | 1021–1024 | para | ≈ On 1.3.4: We refer to Section 1.3.4. We check that (Lie(G^ad))⊂eq Lie(G^ad). We first check that σ_φ normalize… | 1.3.4, 2.4.2, 1.3.2 | ABSENT |  | ST-2 |
| 2.4.4 | 1025–1026 | para | ≈ Extensions of FSHW maps: We refer to (2). Let i∈ I. The simple, adjoint group G_i,k over k is of the form Res_… |  ; Ti1, Subsect. 3.1.2 | ABSENT |  | ST-2 |
| 2.4.5 | 1027–1030 | para | ≈ The Lie context: As σ_φ normalizes g and as φ=σ_φμ(1 p), we have φ^-1(g)=1 p~ F^1(g)⊕ ~ F^0(g)⊕ p~ F^-1(g). Th… |  | ABSENT |  | ST-2 |
| 2.4.6 | 1031–1034 | lemma | ≈ Lemma: We have σ_φG(W(k))σ_φ^-1=G(W(k)) and φ G(B(k))φ^-1=G(B(k)). Proof: We have G(W(k))=G(W(k))∩ GL_M(W(k)) … |  | ABSENT |  | ST-2 |
| 2.4.7 | 1035–1036 | para | ≈ Actions of σ_φ: and φ on subgroup schemes. Let S be the ordered set of smooth, closed subgroup schemes of GL_M… | 2.4.6, 2.3.6 | ABSENT |  | ST-2 |
| 2.4.8 | 1037–1038 | para | ≈ On the variation of σ_φ: . Let g∈ G(W(k)). Let μ_1 be another Hodge cocharacter of (M,φ,G). Let φ_1:=gφ. Let σ… | 2.4.6 | ABSENT |  | ST-2 |
| 2.5 | 1039–1042 | section | ≈ Lie F-isocrystals and parabolic subgroup schemes: 2.5. Lie F-isocrystals and parabolic subgroup schemes By a L… |  | - | section heading/overview | ST-2 |
| 2.5.1 | 1043–1052 | lemma | ≈ Lemma: Let (h,) be a Lie F-isocrystal over k such that h is the Lie algebra of an adjoint group H_B(k) over B(… | 2.3.6, 2.3.13, 2.3.7 ; Bou1, Ch. I, 6.1, Cor. 3; Bou2, Ch. VI, 1.7; DG, Vol. III, Exp. XXVI, Prop. 1.4 | ABSENT |  | ST-2 |
| 2.5.2 | 1053–1054 | remark | ≈ Remark: We have a similar function J:→Q for every root decomposition of h⊗_B(k) K relative to a split maximal … |  | ABSENT |  | ST-2 |
| 2.5.3 | 1055–1056 | para | ≈ The group scheme P: We recall that P is the normalizer of (F^i(M))_i∈ S(a,b) in G, cf. Subsection 1.3.3. Thus … | 1.3.3, 2.5.1, 2.3.6, 2.3.2, 2.3.8 | ABSENT |  | ST-2 |
| 2.5.4 | 1057–1063 | para | ≈ The unipotent radical of P: The centralizer C of Im(μ) in G is a reductive, closed subgroup scheme of G, cf. S… | 2.3.13, 1.3.2 ; DG, Vol. III, Exp. XXVI, Prop. 1.12 (i) | ABSENT |  | ST-2 |
| 2.5.5 | 1064–1065 | para | ≈ The group schemes Q and N: For i∈ S(a,b) let F_i(M):=⊕_j=a^i ~ F^j(M). Let Q be the parabolic subgroup scheme … | 2.5.3, 2.5.4 | ABSENT |  | ST-2 |
| 2.6 | 1066–1070 | section | ≈ Ten group schemes: 2.6. Ten group schemes The goal of this section is to introduce ten types of flat, closed s… |  | - | section heading/overview | ST-2 |
| 2.6.1 | 1071–1075 | para | ≈ Non-negative parabolic subgroup schemes: We recall that φ=σ_φμ(1 p). Thus φ(Lie(Z^0(G)))=Lie(Z^0(G)). Therefor… | 2.5.1, 2.3.8, 2.3.6 | ABSENT |  | ST-2 |
| 2.6.2 | 1076–1088 | para | ≈ Levi subgroups: Let L_G^ad^0(φ)_B(k) be the unique reductive subgroup of P_G^ad^+(φ)_B(k) that has the same ra… | 2.3.6, 2.5.1, 1.3.3 | ABSENT |  | ST-2 |
| 2.6.3 | 1089–1096 | lemma | ≈ Lemma: The flat, closed subgroup scheme L_G^0(φ) of P_G^+(φ) is a Levi subgroup scheme if and only if we have … | 2.4, 2.5.1, 2.3.13, 2.3.9 ; Ko1, 3 | ABSENT |  | ST-2 |
| 2.6.4 | 1097–1100 | example | ≈ Example: If L_G^0(φ) is a Levi subgroup scheme of P_G^+(φ), then from Lemma 2.6.3 we get that L_GL_M^0(φ)=_∈Q … | 2.6.3 | ABSENT |  | ST-2 |
| 2.6.5 | 1101–1104 | para | ≈ Tilde non-negative parabolic subgroup schemes: For i∈ I let _i∈ [0,∞)∩Q be the greatest number such that W(_i)… | 2.6.1, 2.3.6, 2.3.8, 2.6.3 | ABSENT |  | ST-2 |
| 2.6.6 | 1105–1106 | para | ≈ Non-positive parabolic subgroup schemes: Similar arguments show that there is a unique parabolic subgroup sche… | 2.6.1 | ABSENT |  | ST-2 |
| 2.6.7 | 1107–1108 | para | ≈ Extensions: Let k_1 be a perfect field that contains k. In what follows we will use without any extra comment … |  | ABSENT |  | ST-2 |
| 2.7 | 1109–1112 | section | ≈ The opposition principle: 2.7. The opposition principle In this Section we assume that G is quasi-split. Let g… | 2.3.8 ; Bo, Ch. V, Prop. 21.12 | - | section heading/overview | ST-2 |
| 2.7.1 | 1113–1118 | para | ≈ Basic quasi-oppositions: We check that the last opposition at the level of Lie algebras respects the Newton po… | 2.6.1, 2.4.5, 2.3.8 | ABSENT |  | ST-2 |
| 2.7.2 | 1119–1122 | cor | ≈ Corollary: We assume that G is adjoint and quasi-split and that the Newton polygon slope _i introduced in Subs… | 2.6.5, 2.7.1 | ABSENT |  | ST-2 |
| 2.7.3 | 1123–1124 | para | ≈ The opposition of tilde parabolic subgroup schemes: From (3b) we get that ⊕_i∈ I W(_i)(Lie(G_i)[1 p],φ) and ⊕_… | 2.3.1 | ABSENT |  | ST-2 |
| 2.8 | 1125–1128 | section | ≈ Elementary crystalline complements: 2.8. Elementary crystalline complements In this section we include six cry… |  | - | section heading/overview | ST-2 |
| 2.8.1 | 1129–1134 | fact | ≈ Fact: (a) Let (M_1,F^1_1,φ_1) be a filtered Dieudonné module over k that is cyclic in the sense of Definition … | 1.3.8, 1.2.1 | ABSENT |  | ST-2 |
| 2.8.2 | 1135–1138 | lemma | ≈ Lemma: Let the triple (~ M,(F^i(~ M))_i∈ S(a,b),~φ) be as in Definition 1.3.8. If this triple is cyclic, then … | 1.3.8 | ABSENT |  | ST-2 |
| 2.8.3 | 1139–1151 | lemma | ≈ Lemma: Let the triple (~ M,(F^i(~ M))_i∈ S(a,b),~φ) be as in Definition 1.3.8. To ease notations we assume a≥ … | 1.3.8 | ABSENT |  | ST-2 |
| 2.8.4 | 1152–1156 | para | ≈ Connections: Let C be a commutative W(k)-algebra that is p-adically complete. Let M_C be a free C-module of fi… |  | ABSENT |  | ST-2 |
| 2.8.5 | 1157–1160 | fact | ≈ Fact: We assume that we have _~ R(x_i)=x_i^p for each i∈ S(1,m) and that ~ M[1 p] is ~ R[1 p]-generated by Im(… |  | ABSENT |  | ST-2 |
| 2.8.6 | 1161–1162 | para | ≈ PD hulls: Let ~ R and ~I be as in Subsection 2.8.4; we have ~ R/~I=W(k). Let ~ R^PD be the p-adic completion o… | 2.8.4, 1.1 | ABSENT |  | ST-2 |
| 2.8.7 | 1163–1185 | para | ≈ Ramified complements: Let V be a totally ramified, finite, discrete valuation ring extension of W(k). Let e_V:… | 1.4.1, 1.4.2, 1.3, 2.1, 2.6, 3.1, 3.1.8, 1.4.3 | ABSENT |  | ST-2 |
| 3.1 | 1186–1193 | section | ≈ On Hodge cocharacters: 3.1. On Hodge cocharacters For i∈ S(a,b) we have (p^i(φ^-1(M)))∩ M=_j=0^i-a p^jF^i-j(M)… | 1.3.2, 2.5.5 | - | section heading/overview | ST-3 |
| 3.1.1 | 1194–1199 | lemma | ≈ Basic Lemma: If two Hodge cocharacters μ_1 and μ_2 of (M,φ,G) commute, then they coincide. Similarly, if the s… |  | ABSENT |  | ST-3 |
| 3.1.2 | 1200–1207 | lemma | ≈ Lemma: Each element h∈L normalizes φ^-1(M) and therefore hμ h^-1 is a Hodge cocharacter of (M,φ,G). Proof: The… | 2.5.4, 2.5.5, 2.4, 2.4.6 ; DG, Vol. III, Exp. XXII, Prop. 4.1.2 | ABSENT |  | ST-3 |
| 3.1.3 | 1208–1211 | lemma | ≈ Lemma: Let μ_1 be another Hodge cocharacter of (M,φ,G). Then there exists an element g_1∈L such that we have g… | 3.1.2, 3.1.1, 2.3.8 ; DG, Vol. II, Exp. IX, Thm. 3.6 | ABSENT |  | ST-3 |
| 3.1.4 | 1212–1215 | cor | ≈ Corollary: We fix a lift (F^i(M))_i∈ S(a,b) of (M,φ,G). For each lift (F^i_1(M))_i∈ S(a,b) of (M,φ,G), there e… | 3.1.2, 3.1.3 | ABSENT |  | ST-3 |
| 3.1.5 | 1216–1219 | cor | ≈ Corollary: Under the process of associating adjoint Shimura filtered Lie F-crystals, we get a bijection betwee… | 3.1.4, 1.3.5 | ABSENT |  | ST-3 |
| 3.1.6 | 1220–1226 | fact | ≈ Fact: Let h∈L. Then h_2:=φ hφ^-1∈ G(W(k)). Thus (M,hφ h^-1,G) is of the form (M,gφ,G), where g:=hh_2^-1∈ G(W(k… | 3.1.2, 2.4.6, 1.3.2 | ABSENT |  | ST-3 |
| 3.1.7 | 1227–1230 | para | ≈ Canonical split cocharacters: Let μ_W:G_m→ GL_M be the inverse of the canonical split cocharacter of (M,(F^i(M… | 2.4, 2.4.2 ; Wi, p. 512; De5, Prop. 3.1 (c); Wi, p. 513 | ABSENT |  | ST-3 |
| 3.1.8 | 1231–1234 | proof | ≈ Proof of 1.4.3; (a) 1.4.3; (b): We assume that (M,φ,G) is U-ordinary. For s∈1,2 let (F^i_s(M))_i∈ S(a,b) be a … | 1.4.3, 3.1.1 ; Wi, p. 513 | ABSENT |  | ST-3 |
| 3.1.9 | 1235–1239 | cor | ≈ Corollary: We assume that (M,φ,G) is U-ordinary, that (M,(F^i(M))_i∈ S(a,b),φ,G) is a U-canonical lift, and th… | 2.4, 2.4.7, 2.3.6, 2.3.12 | ABSENT |  | ST-3 |
| 3.1.10 | 1240–1241 | def | ≈ Definition: By a positive (resp. a negative) Hodge cocharacter of (M,φ,G) we mean a Hodge cocharacter G_m→ G o… |  | ABSENT |  | ST-3 |
| 3.1.11 | 1242–1246 | lemma | ≈ Lemma: There exist positive (resp. negative) Hodge cocharacters of (M,φ,G). Proof: The intersection P_k∩ P_G^+… | 2.3.1, 3.1.2, 2.3.8 ; Bo, Ch. V, Props. 21.12 and 21.13 (i); DG, Vol. II, Exp. IX, Thm. 3.6 | ABSENT |  | ST-3 |
| 3.1.12 | 1247–1249 | para | ≈ Practical σ-linear automorphisms of M: Let g∈ G(W(k)). Let μ_1:G_m→ G be a positive (resp. a negative) Hodge c… | 2.4.8 | ABSENT |  | ST-3 |
| 3.1.13 | 1250–1253 | lemma | ≈ Descent Lemma for lifts: Let k_1 be a perfect field that contains k and such that we have k=x∈ k_1∣(x)=x;∈ Aut… | 3.1.7 | ABSENT |  | ST-3 |
| 3.2 | 1254–1257 | section | ≈ A general outline: 3.2. A general outline We start the proofs of Theorems 1.4.1 and 1.4.2. Fact 3.2.1 and Subs… | 1.4.1, 1.4.2, 3.2.1, 3.2.2, 3.2.3, 3.8.4, 3.3, 3.4 | - | section heading/overview | ST-3 |
| 3.2.1 | 1258–1270 | fact | ≈ Facts: (a) Let k_1 be a perfect field that contains k. We assume that (M,φ,G)⊗ k_1 is U-ordinary. Then the U-c… | 1.4.3, 3.1.8, 3.1.13 ; Gr1, Prop. (8.5.5) | ABSENT |  | ST-3 |
| 3.2.2 | 1271–1282 | para | ≈ The trivial situation: It is easy to see that the following four statements are equivalent: (a) we have F^1(g)… | 2.4, 2.4.6, 2.2, 2.3.6, 1.4.1, 1.4.2 | ABSENT |  | ST-3 |
| 3.2.3 | 1283–1289 | example | ≈ Standard example: We emphasize that until Subsection 3.8.5 we will assume that G is quasi-split. Let B be a Bo… | 3.8.5, 2.3.8, 3.1.2, 2.4, 2.4.7, 3.8, 2.3.6, 2.6.5 ; Bo, Ch. V, Thm. 19.2; Bo, Ch. V, Sect. 21.11 and Prop. 21.12 | ABSENT |  | ST-3 |
| 3.3 | 1290–1299 | section | ≈ The essence of the proofs of Theorems 1.4.1 and 1.4.2: 3.3. The essence of the proofs of Theorems 1.4.1 and 1.… | 1.4.1, 1.4.2, 3.5, 3.7.2, 3.4, 3.7 | - | section heading/overview | ST-3 |
| 3.3.1 | 1300–1304 | lemma | ≈ Lemma: Let g_2∈ G(W(k)) be such that P_G^+(g_2φ) is a subgroup scheme of P. If g_1∈L and h_1∈ P_G^+(g_2φ)(W(k)… | 2.3.6, 2.4.7, 3.1.6, 2.2, 2.2.1 | ABSENT |  | ST-3 |
| 3.3.2 | 1305–1307 | para | ≈ The non-trivial situation: If statements 3.2.2 (a) to (d) hold, then we have P_G^+(φ)=~ P_G^+(φ)=~ L^0_G(φ)=G … | 3.2.2, 3.3 | ABSENT |  | ST-3 |
| 3.4 | 1308–1325 | section | ≈ The split, adjoint, cyclic context: 3.4. The split, adjoint, cyclic context Sections 3.4 to 3.6 are the very h… | 3.6, 1.4.1, 3.3, 3.2.3, 2.4.5, 1.3.4, 3.3.2, 3.4.4 | - | section heading/overview | ST-3 |
| 3.4.1 | 1326–1332 | para | ≈ Newton Polygon slopes: Let g∈ G(W(k)). Let H_g (resp. H) be the set of Newton polygon slopes of the Lie F-isoc… |  | ABSENT |  | ST-3 |
| 3.4.2 | 1333–1349 | para | ≈ Parabolic decompositions: Each parabolic subgroup scheme Q of G is a product Q=_i∈ I Q∩ G_i of parabolic subgr… | 3.1.12, 2.3.6, 2.4.8, 2.3.8, 2.4.6 | ABSENT |  | ST-3 |
| 3.4.3 | 1350–1363 | para | ≈ Root decompositions: Let t_i:=t∩ g_i and b_i:=b∩ g_i. Let T_i:=T∩ G_i. Let _i be the set of roots of g_i relat… | 1.3.2, 2.3.6 | ABSENT |  | ST-3 |
| 3.4.4 | 1364–1373 | para | ≈ The order e: Let __1 be the permutation of _1 defined by _^n. It normalizes _1, _1^+, and _1^-. Let e be the o… |  | ABSENT |  | ST-3 |
| 3.4.5 | 1374–1383 | para | ≈ Simple roots: We recall that G_m acts on g through μ via the trivial, identical, and the inverse of the identi… | 1.3.2 ; Bou2, plates VII to IX; Sa; De3; Se1; Bou3, Ch. VIII, 7.4, Rm. | ABSENT |  | ST-3 |
| 3.4.6 | 1384–1399 | para | ≈ Highest root: The highest root _h of _1^+ depends on X. It is (cf. [Bou2, plates I to VI]): (a) _1+_2++_ if X=… |  ; Bou2, plates I to VI | ABSENT |  | ST-3 |
| 3.4.7 | 1400–1410 | para | ≈ The 's: Let i∈~ I. If l_i=0 let _i:=0. If l_i≠ 0 let _i∈ S(1,) be the unique number such that l_i acts (under … | 3.4.1 | ABSENT |  | ST-3 |
| 3.4.8 | 1411–1421 | para | ≈ The sets E and ~E: Let E:=_i∣i∈~ I_1⊂eq S(1,). We have ∩_i∈~ I_1 n__i=∩_x∈ E n_x. If E≥ 2, then we are in case… |  ; Bou2, plate I | ABSENT |  | ST-3 |
| 3.4.9 | 1422–1427 | para | ≈ Types: We refer to the en+2-tuple (X,e,_1,_2,,_en) as the type of (M,φ,G) and to the en-tuple (_1,_2,,_en) as … | 3.4.5 | ABSENT |  | ST-3 |
| 3.4.10 | 1428–1433 | para | ≈ The smallest Newton polygon slope: From (6a) and the numberings in Subsection 3.4.5 we get that φ^en(g_α)=p^n_… | 3.4.5 | ABSENT |  | ST-3 |
| 3.4.11 | 1434–1439 | fact | ≈ Fact: The sets H and H_g are subsets of the interval [-,]. They are symmetric with respect to the mid-point 0 … |  ; Ka2, 1.4.1 | ABSENT |  | ST-3 |
| 3.4.12 | 1440–1447 | para | ≈ Multiplicities of - as ranks: From (7) we get that W(-)(g,φ)∩ g_1=∩_i∈ ~ I_1n__i=∩_x∈~E n_x. Thus m_-:=rk_W(k)… | 3.4.1 | ABSENT |  | ST-3 |
| 3.4.13 | 1448–1452 | remark | ≈ FSHW invariants as multiplicities of -: Let g∈ G(k) be the reduction of g∈ G(W(k)) modulo p. The pair (g,g) is… |  | ABSENT |  | ST-3 |
| 3.4.14 | 1453–1461 | remark | ≈ Normalizer of W()(g: ,gφ). As W()(g,gφ) is a direct summand of g we can speak about its normalizer ~ P_G^+(gφ)… | 3.4.11, 3.4.1, 2.6.5, 2.7.1 | ABSENT |  | ST-3 |
| 3.4.15 | 1462–1469 | lemma | ≈ Lemma: We have W_1^+(g)⊗_W(k) k⊂eq u__1:=u__1⊗_W(k) k=F^1(g_1)⊗_W(k) k. Proof: We can assume that k=k. Let s:=… |  | ABSENT |  | ST-3 |
| 3.4.16 | 1470–1471 | cor | ≈ Corollary: If k=k, then W_1^+(g)=~ W_1^+(g). |  | ABSENT |  | ST-3 |
| 3.4.17 | 1472–1475 | lemma | ≈ Lemma: The group S^+_1(g)∩ (P_k∩ G_1,k) is a parabolic subgroup of G_1,k and thus it contains a Borel subgroup… | 2.5.4, 3.4.15, 2.3.1 | ABSENT |  | ST-3 |
| 3.4.18 | 1476–1479 | lemma | ≈ Lemma: We assume that W_1^+(g)≠ 0. Then the following two pairs (P_G^+(gφ)_k∩ G_1,k,W_1^+(g)⊗_W(k) k) and (P_G… | 3.4.14, 2.7.2 | ABSENT |  | ST-3 |
| 3.4.19 | 1480–1492 | notation | ≈ Notations and Weyl elements: For i∈~ I_1 let P__i;;;and;;;Q__i be the parabolic subgroup schemes of G_1 whose … | 2.3.3, 3.4.5, 2.3.6, 2.5.4, 2.5.5 | ABSENT |  | ST-3 |
| 3.5 | 1493–1512 | section | ≈ The proof of the property 3.3 (a): 3.5. The proof of the property 3.3 (a) We recall that G is split, adjoint, … | 3.3, 3.4.7, 3.4.10, 3.4.13, 3.4.19, 3.6, 3.7 | - | section heading/overview | ST-3 |
| 3.5.1 | 1513–1543 | prop | ≈ Proposition: We consider a k-linear endomorphism of g_1 of the form _x,^h_y, where x,y∈ E and h∈ G_1(k). Then … | 3.4.19 ; Bo, Ch. V, 21; DG, Vol. III, Exp. XXII, Thm. 1.1; DG, Vol. III, Exp. XXII, Prop. 5.6.1; Va5, proof of Prop. 3.6 | ABSENT |  | ST-3 |
| 3.5.2 | 1544–1591 | thm | ≈ Theorem: We assume that X≠ E_6 and that E=x,y has two elements. Then _k (_x(^hn_y))≤_k(n_x∩n_y). Thus, if h is… | 2.3.3, 2.3.1 ; Bou2, plate I; Bou2, plate IV | ABSENT |  | ST-3 |
| 3.5.3 | 1592–1618 | proof | ≈ Proof of (9) for X=E_6 and E: =2. We consider the case when X=E_6 and the set E=x,y has two elements. We have … | 3.5.2, 3.4.14, 3.4.17, 2.5.2, 2.5.1, 2.3.3, 3.4.15, 2.7.1 ; Bou2, plate V; Bou, plate V | ABSENT |  | ST-3 |
| 3.5.4 | 1619–1639 | proof | ≈ Proof of (9): We now prove inequality (9) in three Steps. Step 1. If E=x, then inequality (9) holds as rk_W(k)… | 3.4.15, 3.5.3, 3.5.2, 3.4.8, 3.3 | ABSENT |  | ST-3 |
| 3.6 | 1640–1643 | section | ≈ Formulas for group normalizers: 3.6. Formulas for group normalizers See Lemma 3.4.15 and Corollary 3.4.16 for … | 3.4.15, 3.4.16, 3.6.1, 3.6.2, 3.6.3, 3.6.4, 3.4.8 | - | section heading/overview | ST-4 |
| 3.6.1 | 1644–1653 | para | ≈ Chevalley rule: Let α,∈_1 with α≠ -. If α+ _1 let g_α+:=0 and g_α+:=0. We have (cf. Chevalley rule of [DG, Vol… |  ; DG, Vol. III, Exp. XXIII, Cor. 6.5 | ABSENT |  | ST-4 |
| 3.6.2 | 1654–1672 | thm | ≈ Theorem: We assume that (5) holds, that G is split, adjoint, that I=S(1,n), and that =(1 n). We also assume th… | 3.4.17, 2.3.1, 3.4.12, 3.4.13, 3.4.14, 3.4.15, 2.3.4, 3.5 ; Bo, Ch. IV, Prop. 14.22 (ii) | ABSENT |  | ST-4 |
| 3.6.3 | 1673–1684 | cor | ≈ Corollary: We assume that (5) holds, that G is split, adjoint, that I=S(1,n), and that =(1 n). We have P_G^+(φ… | 2.3.6, 3.6.2, 2.3.8, 3.4.2, 3.6.1 | ABSENT |  | ST-4 |
| 3.6.4 | 1685–1688 | cor | ≈ Corollary: We assume that (5) holds, that G is split, adjoint, that I=S(1,n), and that =(1 n). Then for each e… | 3.6.2, 3.6.3, 3.5, 3.4.2, 2.3.3 | ABSENT |  | ST-4 |
| 3.7 | 1689–1692 | section | ≈ The proof of the property 3.3 (b): 3.7. The proof of the property 3.3 (b) We come back to Section 3.3. Thus th… | 3.3 | - | section heading/overview | ST-4 |
| 3.7.1 | 1693–1729 | thm | ≈ Theorem: We recall that (5) holds. Let g∈~ P_G^+(φ)(W(k)). We write g=ur, where u∈~ U_G^+(φ)(W(k)) and r∈~ L^0… | 2.3.6, 2.6.2, 2.6.6, 3.3, 3.4.12, 2.3.3, 2.4.6, 3.4.3 ; Wi, p. 513 | ABSENT |  | ST-4 |
| 3.7.2 | 1730–1735 | proof | ≈ End of the proof of 3.3 (b): To check the ``if" part of the property 3.3 (b) we can assume that g∈~ L^0_G(φ)(W… | 3.3, 3.7.1, 3.4, 3.6.2, 3.6.3, 3.4.2, 2.4.5, 2.3.1 | ABSENT |  | ST-4 |
| 3.8 | 1736–1739 | section | ≈ End of the proofs of Theorems 1.4.1 and 1.4.2: 3.8. End of the proofs of Theorems 1.4.1 and 1.4.2 In Subsectio… | 1.4.1, 1.4.2, 3.8.1, 3.8.4, 3.8.5, 3.2.2 | - | section heading/overview | ST-4 |
| 3.8.1 | 1740–1741 | proof | ≈ Proof of 1.4.1; (a) 1.4.1; (c): We show that 1.4.1; (a) 1.4.1; (c). Let g∈ G(W(k)) be such that (M,gφ,G) is Sh… | 1.4.1, 3.3, 2.4.5, 3.2.3, 2.3.6, 2.3.1, 3.3.1, 3.4.13 | ABSENT |  | ST-4 |
| 3.8.2 | 1742–1754 | proof | ≈ Proof of 1.4.1; (b) 1.4.1; (a), part I: a specialization argument: In this and the next Subsection we will pro… | 1.4.1, 3.3.2, 1.3.2, 3.2.1, 3.8.4 ; Ka2, 1.4.3 or 1.5; Ka2; Ka2, 2.3.1 and 2.3.2; Bou1, Ch. I, 6, Prop. 1 | ABSENT |  | ST-4 |
| 3.8.3 | 1755–1760 | proof | ≈ Proof of 1.4.1; (b) 1.4.1; (a), part II: end of the argument: Let now g∈ G(W(k)) be such that the Newton polyg… | 1.4.1, 3.8.2, 3.4.11, 3.4.13, 3.3, 3.6.3, 3.7.1, 3.2.3 | ABSENT |  | ST-4 |
| 3.8.4 | 1761–1771 | thm | ≈ Proof of Theorem 1.4.2: We check that if ~ P_G^+(φ)=P_G^+(φ), then 1.4.1; (c) 1.4.1; (a). Let g∈ G(W(k)) be su… | 1.4.2, 1.4.1, 3.3, 3.1.2, 3.3.1, 3.2.2, 3.4.12, 3.4.13 | ABSENT |  | ST-4 |
| 3.8.5 | 1772–1780 | step | ≈ The non quasi-split case: We know that Theorem 1.4.1 holds if G is quasi-split, cf. Subsections 3.8.1 and 3.8.… | 1.4.1, 3.8.1, 3.8.3, 2.3.8, 3.8.2, 3.3.2, 3.2.1, 3.1.11 ; Bo, Ch. V, Prop. 16.6; Bo, Ch. V, Cor. 18.3; Bo, Ch. V, Prop. 20.5 | ABSENT |  | ST-4 |
| 3.9 | 1781–1798 | section | ≈ On Hasse--Witt invariants: 3.9. On Hasse--Witt invariants We consider the case when a=0. We refer to the multi… | 1.3.4, 1.4.2, 1.4.1, 3.4.6, 3.4.8, 1.4.3, 1.4.4, 2.1 | - | section heading/overview | ST-4 |
| 4.1 | 1799–1802 | section | ≈ Proof of Theorem 1.4.3: 4.1. Proof of Theorem 1.4.3 See Subsection 3.1.8 for the implication 1.4.3; (a) 1.4.3;… | 1.4.3, 3.1.8 | - | section heading/overview | ST-4 |
| 4.1.1 | 1803–1826 | proof | ≈ Proof of 1.4.3; (b) 1.4.3; (c): We assume that the statement 1.4.3; (b) holds and we prove that the statement … | 1.4.3, 3.1.8, 2.4, 2.4.2, 3.1.9, 2.6.3, 2.4.1, 2.8.2 ; Bo, Ch. AG, Sect. 14.2, Prop. | ABSENT |  | ST-4 |
| 4.1.2 | 1827–1836 | proof | ≈ Proofs of 1.4.3; (c) 1.4.3; (d) and 1.4.3; (d) 1.4.3; (b): Due to the uniqueness parts of statements 1.4.3; (b… | 1.4.3, 3.1.13, 3.1.7, 2.3.8, 4.1.1, 3.1.1, 2.6.3 ; Wi, p. 513 | ABSENT |  | ST-4 |
| 4.1.3 | 1837–1842 | thm | ≈ End of the proof of Theorem 1.4.3: The four statements of Theorem 1.4.3 are equivalent, cf. Section 4.1 and Su… | 1.4.3, 4.1, 4.1.1, 4.1.2, 2.8.3 | ABSENT |  | ST-4 |
| 4.1.4 | 1843–1846 | para | ≈ Canonical cocharacters: Let (M,(F^i(M))_i∈ S(a,b),φ,G) be a U-canonical lift. As pointed out in Subsection 4.1… | 4.1.1, 2.3.9, 3.1.8, 1.4.3 | ABSENT |  | ST-4 |
| 4.1.5 | 1847–1850 | para | ≈ Automorphisms: Let (M,φ,G) be a Shimura p-divisible object over k. By an automorphism (resp. an inner automorp… | 1.4.3 | ABSENT |  | ST-4 |
| 4.1.6 | 1851–1854 | lemma | ≈ Lemma: We assume that k=k. If there exists a lift (F^i(M))_i∈ S(a,b) of (M,φ,G) that is normalized by every in… | 4.1.2 | ABSENT |  | ST-4 |
| 4.1.7 | 1855–1858 | para | ≈ Automorphisms as Z: _p-valued points. We consider the case when k=k and (M,φ,G) is U-ordinary. Let μ:G_m→ G, σ… | 4.1.1, 1.4.3, 4.1.4, 2.3.13, 2.3.6 | ABSENT |  | ST-4 |
| 4.2 | 1859–1874 | section | ≈ Proofs of Theorem 1.4.4 and Corollary 1.4.5: 4.2. Proofs of Theorem 1.4.4 and Corollary 1.4.5 Until Subsection… | 1.4.4, 1.4.5, 4.2.1, 4.1.1, 3.1.7, 2.4.1, 4.1.7, 2.3.8 ; Se2, Ch. III, 2, case 2.3 a) | - | section heading/overview | ST-4 |
| 4.2.1 | 1875–1878 | proof | ≈ Proof of 1.4.5: To prove Corollary 1.4.5 we can assume that G is adjoint, cf. Corollary 3.1.5. We first assume… | 1.4.5, 3.1.5, 3.8.2, 1.4.1, 1.4.4, 3.2.1 ; BLR, Ch. 6, Sect. 6.1, Thm. 6 | ABSENT |  | ST-4 |
| 4.2.2 | 1879–1880 | remark | ≈ Remark: The fact that 1.4.1; (a) 1.4.1; (b) follows also from the existence of the quintuple (22) and from [RR… | 1.4.1, 3.2.3, 3.4.11, 1.4.2, 1.4.4, 3.8.1, 3.8.3, 3.8.2 ; RR, Thm. 4.2; RR | ABSENT |  | ST-4 |
| 4.3 | 1881–1884 | section | ≈ Complements: 4.3. Complements We end this Chapter with five complements. |  | - | section heading/overview | ST-4 |
| 4.3.1 | 1885–1896 | prop | ≈ Proposition: Let (M,(F^i(M))_i∈ S(a,b),φ,G) be an Sh-canonical lift. (a) We have Lie(P_G^+(φ))⊂eq F^0(g)=~ F^0… | 2.5.3, 2.5.5, 4.2, 3.4.3, 2.3.6, 2.4.6, 1.3.2, 1.4.1 | ABSENT |  | ST-4 |
| 4.3.2 | 1897–1900 | para | ≈ Inheritance properties: We consider the case when k=k and (M,φ,G) is Sh-ordinary (resp. U-ordinary). Let G_Z_p… | 4.1.1, 1.4.3, 2.3.13, 2.3.8 | ABSENT |  | ST-4 |
| 4.3.3 | 1901–1906 | para | ≈ U-ordinariness via Sh-ordinariness: We assume that (M,(F^i(M))_i∈ S(a,b),φ,G) is an Sh-canonical lift. Let G^ … | 1.4.3, 2.6.3, 4.1.4 | ABSENT |  | ST-4 |
| 4.3.4 | 1907–1908 | para | ≈ Finiteness of U-ordinary classes: We consider the case when k=k and (M,φ,G) is U-ordinary. Referring to Subsec… | 4.3.2, 3.2.3, 1.4.4 | ABSENT |  | ST-4 |
| 4.3.5 | 1909–1930 | example | ≈ Example for N_U: In this Subsection we assume that G is split, adjoint and we use the notations of Section 3.4… | 3.4, 4.3.2, 4.3.4, 1.4.3, 2.6.3, 2.3.6, 3.4.2, 3.4.3 | ABSENT |  | ST-4 |
| 5.1 | 1931–1936 | section | ≈ Sign p-divisible groups: 5.1. Sign p-divisible groups Let μ:G_m→ G, σ_φ=φμ(p), M_Z_p, G_Z_p, T^(0), and T^(0)_… | 4.1.1, 4.2, 2.6, 4.1.4, 4.3.1, 2.3.3 | - | section heading/overview | ST-5 |
| 5.1.1 | 1937–1948 | def | ≈ Definitions: We call the p-divisible group D^*0 over k whose Dieudonné module is (s^*,φ(*)), as the standard n… | 1.2.1, 2.6.2, 2.7 | ABSENT |  | ST-5 |
| 5.1.2 | 1949–1952 | lemma | ≈ Lemma: The W(k)-submodule u^- of g is the smallest direct summand of g that contains ~ F^-1(g) and is left inv… | 4.2, 1.4.1, 1.4.4, 3.4, 3.4.7 | ABSENT |  | ST-5 |
| 5.1.3 | 1953–1956 | lemma | ≈ Lemma: The p-divisible group D^*_W(k) is cyclic. Proof: As L_G^0(φ) is the centralizer of T^(0) in G (cf. Subs… | 4.1.7, 1.4.3, 2.8.1 | ABSENT |  | ST-5 |
| 5.1.4 | 1957–1958 | para | ≈ Groups of automorphisms: Each automorphism of (M,φ,G) normalizes (F^i(M))_i∈ S(a,b) and u^* and therefore it d… | 1.2.1 | ABSENT |  | ST-5 |
| 5.2 | 1959–1963 | section | ≈ Minimal decompositions: 5.2. Minimal decompositions Until Section 5.4 we will assume that G is adjoint, that I… | 5.4, 3.4, 3.4.11, 3.4.4, 3.4.3, 3.4.5 | - | section heading/overview | ST-5 |
| 5.2.1 | 1964–2001 | prop | ≈ Proposition: There exists a unique direct sum decomposition (u^*,φ(*))=⊕_j∈ J (u^*_j,φ(*)) (23) such that the … | 3.4.3, 3.4.4, 3.4.5, 3.6.1, 5.1.2, 3.4.1 ; Bou2, plates I to VI; DG, Vol. III, Exp. XXII, Cor. 5.6.5 | ABSENT |  | ST-5 |
| 5.2.2 | 2002–2009 | para | ≈ Simple properties: (a) If the group scheme U_j is (resp. is not) commutative, then we say j is of type 1 (resp… | 5.2.1 | ABSENT |  | ST-5 |
| 5.2.3 | 2010–2017 | remark | ≈ Remark: The direct summands u^*_j of u^* are normalized by every inner automorphism of (M,φ,G) defined by an e… | 5.2.1, 5.3.6 | ABSENT |  | ST-5 |
| 5.2.4 | 2018–2027 | para | ≈ Duality: The non-degenerate Killing form K on g induces a bilinear form b_j:u_j^-⊗ u_j^+→ W(k). If α, ∈_i and … |  ; Hu, Ch. II, Subsect. 8.1, Prop.; Hu, Ch. II, Subsect. 10.4, Lemma C | ABSENT |  | ST-5 |
| 5.2.5 | 2028–2035 | para | ≈ Commutating maps: Let J_3:=(j_1,j_2,j_3)∈ J^3∣0≠ [u_j_1^-,u_j_2^-]⊂eq u_j_3^-. We can have an element (j_1,j_1… | 3.6.1 | ABSENT |  | ST-5 |
| 5.2.6 | 2036–2045 | para | ≈ Standard reductive subgroup schemes: Let j∈ J. It is easy to check that [Lie(U_j^+),Lie(U_j^-)]⊂eq Lie(T). Thu… | 5.4.2, 5.4.7, 5.10.1, 4.3.2 | ABSENT |  | ST-5 |
| 5.2.7 | 2046–2052 | example | ≈ Example: Let (e_1,,e_n) be the standard ordered W(k)-basis for W(k)^n. We consider the case when E has only on… | 3.4.5, 4.1.1, 1.2.1 | ABSENT |  | ST-5 |
| 5.2.8 | 2053–2059 | example | ≈ Example: We consider the case when n=1, e=2, X=D_ with ≥ 4, and E=-1,. For what follows, it is irrelevant if _… | 5.2.7 ; Bou2, plate IV; He, Ch. III, 8, (11) | ABSENT |  | ST-5 |
| 5.2.9 | 2060–2072 | example | ≈ Example: We consider the case when e=1, X=A_, ≥ 3, and E=S(1,). Thus n≥. We have P_G^+(φ)∩ G_1=∩_x=1^ P_x=B∩ G… | 3.6.3, 5.2.4, 1.4.6, 5.2.7 ; He, Ch. III, 8, (5) | ABSENT |  | ST-5 |
| 5.2.10 | 2073–2076 | example | ≈ Example: We consider the case when n=1, e=2, and X=A_2. Thus G_Z_p is a PGU_3 group scheme. Let j∈ J=J. Thus j… | 5.2.11 | ABSENT |  | ST-5 |
| 5.3 | 2077–2080 | section | ≈ Formal Lie groups: the adjoint, cyclic case: 5.3. Formal Lie groups: the adjoint, cyclic case Let C_A (resp. C… | 5.2, 5.2.1 | - | section heading/overview | ST-5 |
| 5.3.1 | 2081–2089 | remark | ≈ The first formal Lie group: By the first formal Lie group F_1 of (M,φ,G) we mean the formal Lie group over Spf… | 5.2.2, 5.2.1 | ABSENT |  | ST-5 |
| 5.3.2 | 2090–2101 | para | ≈ Bilinear morphisms: Let (j_1,j_2,j_3)∈ J_3. It is known that to (24) corresponds naturally a (non-zero) biline… |  ; Wa, 14.4; BM, Rm. 4.3.2 (i) | ABSENT |  | ST-5 |
| 5.3.3 | 2102–2109 | lemma | ≈ Lemma: For this Lemma only, we will take k to be an arbitrary perfect field of characteristic p. Let D_W(k) be… |  ; Il, Thm. 4.8 | ABSENT |  | ST-5 |
| 5.3.4 | 2110–2128 | remark | ≈ The second formal Lie group: Let s_1<s_2<<s_J be the elements of J listed increasingly. We now construct a sec… |  | ABSENT |  | ST-5 |
| 5.3.5 | 2129–2134 | remark | ≈ Remarks: (a) The nilpotent class of F_2(Z) is at most E. If E≥ 2, then it is easy to see that the identities o… | 3.6.1, 3.4.9 | ABSENT |  | ST-5 |
| 5.3.6 | 2135–2139 | example | ≈ Example: Let e=3. The set J has five elements s_1,,s_5. They can be described via J=s_1,,s_5 as follows: s_5:=… | 5.2.1, 5.2.3 | ABSENT |  | ST-5 |
| 5.3.7 | 2140–2145 | example | ≈ Example: We assume that E=2. Let x_j, y_j_1,j(Z). Let z_j:=x_j+y_j. Let J(2):=j∈ J∣a_j=2, where a_j is as in t… | 5.2.1, 5.3.4 | ABSENT |  | ST-5 |
| 5.4 | 2146–2149 | section | ≈ Formal Lie groups: the general case: 5.4. Formal Lie groups: the general case We do not assume any more that G… | 5.2, 5.3.5, 5.2.1 | - | section heading/overview | ST-5 |
| 5.4.1 | 2150–2160 | para | ≈ Functorial aspects: Let ~ G be a reductive, closed subgroup scheme of G obtained as in Subsection 4.3.2. Thus … | 4.3.2, 1.2.1, 5.2.4 | ABSENT |  | ST-5 |
| 5.4.2 | 2161–2183 | remark | ≈ Remarks: (a) For each cyclic p-divisible group D_0 over W(k) there exists an Sh-ordinary p-divisible object (M… | 5.2.7, 5.1.3, 5.2.4, 5.4.1, 5.3, 5.2.1, 5.2.6, 5.2 ; Fa2, 7; Me; Ka1; De4; BBM | ABSENT |  | ST-5 |
| 6.1 | 2184–2209 | section | ≈ Fontaine comparison theory: 6.1. Fontaine comparison theory Let k be a perfect field of characteristic p. We f… | 1.5.3, 2.8.7 ; Fa2, 4; Fa2, 8; Fa2, 4, p. 125; Fo2, Ch. 2; Fo1 | - | section heading/overview | ST-5 |
| 6.1.1 | 2210–2213 | thm | Fontaine comparison for z∈N(V): crystalline tensors t_α attached to Hodge cycles |  ; Va3, Principle 5.2.16; Bl, Thm. (3.1); Va3, Subsect. 5.2; Bl, Thm. (0.3) | ABSENT |  | ST-5 |
| 6.1.2 | 2214–2217 | cor | ≈ Corollary: For all α we have φ(t_α)=t_α. Proof: The cycle w_α^A involves no étale Tate twist. Thus i_A[1 _0] t… | 6.1.1 | ABSENT |  | ST-5 |
| 6.1.3 | 2218–2219 | remark | ≈ Remark: We have φ(Lie(~ G_B(k)))=Lie(~ G_B(k)), cf. Corollary 6.1.2. As in Subsection 3.1.7 we argue that the … | 6.1.2, 3.1.7, 1.5.3 | ABSENT |  | ST-5 |
| 6.1.4 | 2220–2223 | para | ≈ The group schemes G^0_Z: _(p) and ~ G^0. Let G^0_Q be the subgroup of G_Q that fixes ψ. Let G^0_Z_(p) be the Z… | 2.3.12 | ABSENT |  | ST-5 |
| 6.1.5 | 2224–2246 | fact | ≈ Simple facts: Until the end we assume that (f,L,v) is a standard Hodge situation. Thus ~ G is a reductive grou… | 1.5.1, 6.2, 6.1.2, 6.1, 1.5.2 | ABSENT |  | ST-5 |
| 6.1.6 | 2247–2252 | para | ≈ The adjoint context: Let ^ad:Lie(~ G^ad_B(k))~→ Lie(G^ad_B(k)) be the Lie isomorphism over B(k) that is define… | 1.3.2 ; Ti2, end of Subsect. 2.5; Ti2, Subsect. 3.2 | ABSENT |  | ST-5 |
| 6.1.7 | 2253–2260 | para | ≈ New tensors: Until Subsection 6.1.9 we assume that the following two conditions hold: (i) there exists a maxim… | 6.1.9, 1.2.1 | ABSENT |  | ST-5 |
| 6.1.8 | 2261–2268 | lemma | ≈ Lemma: Let be the Z_p-span of v_α∣α_0. Then is the Lie algebra of a maximal torus ~ T_ et of the reductive, cl… | 4.3.2, 2.3.12 | ABSENT |  | ST-5 |
| 6.1.9 | 2269–2272 | remark | ≈ Two variants: (a) If (M,F^1,φ,~ G) is an Sh-canonical lift, then condition 6.1.7 (i) holds (cf. Subsection 4.3… | 6.1.7, 4.3.2, 6.1.8, 1.5.1 ; De3, axiom (2.1.1.2); Ha, Lem. 5.5.3 | ABSENT |  | ST-5 |
| 6.2 | 2273–2296 | section | ≈ Deformation theory: 6.2. Deformation theory We start with some notations that describe the concrete principall… | 6.2.1, 6.2.3, 6.2.6, 6.2.7, 6.2.9, 2.8.4, 6.1.2 | - | section heading/overview | ST-6 |
| 6.2.1 | 2297–2310 | remark | ≈ An explicit deformation of (M,F^1,φ,_M,(t_α: )_α). Let M=F^1⊕ F^0 be the direct sum decomposition normalized b… | 2.5.5, 2.8.5, 2.8.4 ; Fa2, 7; Fa2, Thm. 10 | ABSENT |  | ST-6 |
| 6.2.2 | 2311–2326 | prop | ≈ Proposition: The following three things hold: (a) for each element α we have _0(t_α)=0; (b) each tensor t_α be… | 2.8.4, 1.3.2 | ABSENT |  | ST-6 |
| 6.2.3 | 2327–2349 | para | ≈ GD rings: By a GD ring over W(k) we mean a triple (C,_C,(I_q)_q∈N), where C is a commutative W(k)-algebra, _C … | 6.2.4, 2.8.4 ; Fa2, 7 | ABSENT |  | ST-6 |
| 6.2.4 | 2350–2373 | thm | Deformation theorem over GD rings (Frobenius-compatible lifts) | 6.2.3, 6.2.2 ; Fa2, Thm. 10 | ABSENT |  | ST-6 |
| 6.2.5 | 2374–2379 | para | ≈ Complements to 6.2.3 and 6.2.4: (a) If I_q/I_q+1 is a free W(k)-module of finite rank, then property (29) can … | 6.2.3, 6.2.4, 2.8.6 ; Fa2, 7, Rm. iii), p. 136; Fa1; Fa2, Thm. 10 | ABSENT |  | ST-6 |
| 6.2.6 | 2380–2400 | para | ≈ First applications of 6.2.4: From Theorem 6.2.4 applied to (R,_R,I), we get the existence of a unique morphism… | 6.2.4, 6.2 | ABSENT |  | ST-6 |
| 6.2.7 | 2401–2416 | prop | ≈ Proposition: The following four things hold: (a) the morphism e_0:Spec(R)→ Spec(R_0) of W(k)-schemes is an iso… | 6.2.2, 6.2.6, 6.2.3, 6.1.4 ; Va3, proof of Prop. 3.4.1 | ABSENT |  | ST-6 |
| 6.2.8 | 2417–2437 | prop | ≈ Proposition: We assume that k=k. Let y_1(k) be such that it factors through the same connected component of N_… | 6.2.6, 6.2.7, 3.1.3 | ABSENT |  | ST-6 |
| 6.2.9 | 2438–2448 | prop | ≈ Proposition: We assume that the Newton polygon of (M,φ) is the same as the Newton polygon of (M_gen,φ_gen). Th… | 3.2.1, 6.2.8, 1.4.1, 6.2.1, 6.2.4, 1.4.5 | ABSENT |  | ST-6 |
| 6.3 | 2449–2452 | section | ≈ Proof of Theorem 1.6.1: 6.3. Proof of Theorem 1.6.1 Let N^0_k(v) be a connected component of N_k(v). Its field… | 1.6.1, 6.1, 6.2.9 ; Ka2, 2.3.1 and 2.3.2 | - | section heading/overview | ST-6 |
| 6.3.1 | 2453–2458 | prop | Sh-ordinary points: Newton polygon / Lie isomorphism characterizations (proof of 1.6.1) | 6.1.6, 3.4.3, 6.2.9, 3.1.5, 1.4.1, 1.4.4 | ABSENT |  | ST-6 |
| 6.3.2 | 2459–2466 | prop | ≈ Proposition: We assume that k=k and that y(k) belongs to O^0(k). Then the Newton polygon N of (M,φ,~ G) is the… | 6.1.5, 6.3.1 | ABSENT |  | ST-6 |
| 6.3.3 | 2467–2474 | cor | ≈ Corollary: We assume that k=k and that y(k) belongs to O^0(k). We take μ:G_m→~ G to be the canonical cocharact… | 6.3.1, 4.1.4, 4.3.2, 3.1.1, 6.3.2 | ABSENT |  | ST-6 |
| 6.3.4 | 2475–2478 | fact | ≈ Fact: The Shimura filtered F-crystal (M,F^1,φ,(t_α)_α) attached to z(W(k)) depends only on the G_Q(A_f^(p))-or… |  ; Va3, Subsect. 4.1 | ABSENT |  | ST-6 |
| 6.3.5 | 2479–2484 | thm | ≈ End of proof of Theorem 1.6.1: We take O to be the union of O^0's, where N^0_k(v) runs through all connected c… | 1.6.1, 6.3.2, 6.3.4, 3.2.1, 6.3, 1.4.1, 6.2.8, 6.3.1 | ABSENT |  | ST-6 |
| 6.4 | 2485–2488 | section | ≈ The existence of geometric lifts: 6.4. The existence of geometric lifts We recall that z(W(k)) is a lift of y(… | 6.2.1, 6.4.6 | - | section heading/overview | ST-6 |
| 6.4.1 | 2489–2492 | fact | ≈ Fact: Let y(k). Let z_1(W(k)) be another lift of y. Let (M,F^1_1,φ,~ G) be the Shimura filtered F-crystal atta… | 6.2.7, 3.1.4 ; Wi, p. 513 | ABSENT |  | ST-6 |
| 6.4.2 | 2493–2508 | para | ≈ On PD hulls: For l∈N let I^[l] (resp. I_0^[l]) be the l-th ideal of the divided power filtration of R^PD (resp… | 2.8.4, 6.2, 3.1.2, 6.4.1, 3.1.4 ; BBM; BM | ABSENT |  | ST-6 |
| 6.4.3 | 2509–2514 | cor | ≈ Corollary: For every positive integer l the morphism F^1 p_0,l:Spec(R^PD/I^[l][1 p])→ Spec(R_0^PD/I_0^[l][1 p]… |  | ABSENT |  | ST-6 |
| 6.4.4 | 2515–2519 | step | ≈ On the case p=2: We refer to Section 6.1 with p=2. Therefore i_A:M⊗_W(k) B^+(W(k))↪ H^1⊗_Z_p B^+(W(k)) is the … | 6.1 ; Fa2, 4, p. 125; Fo2, Subsect. 2.3.4; Fa2, Thm. 5 | ABSENT |  | ST-6 |
| 6.4.5 | 2520–2521 | fact | ≈ Fact: We assume that p=2. Let j_A:F^0⊗_W(k) gr^1⊕ F^1⊗_W(k) gr^0→ H^1⊗_Z_2 gr^1 be the W(k)^-linear map induce… |  | ABSENT |  | ST-6 |
| 6.4.6 | 2522–2548 | prop | ≈ Proposition: Let y(k). Let ~ n∈ Ker(N_0(W(k))→ N_0(k)). We have: (a) If p≥ 3, then there exists a unique lift … | 6.4.5, 6.2.7, 1.2.1 ; Ta1, Subsect. 4.2, Cor. 2 | ABSENT |  | ST-6 |
| 6.5 | 2549–2552 | section | ≈ Proofs of Theorems 1.6.2 and 1.6.3: 6.5. Proofs of Theorems 1.6.2 and 1.6.3 In Subsections 6.5.1, 6.5.3, 6.5.4… | 1.6.2, 1.6.3, 6.5.1, 6.5.3, 6.5.4, 6.5.7, 6.5.8, 6.5.2 | - | section heading/overview | ST-7 |
| 6.5.1 | 2553–2556 | thm | ≈ Proof of Theorem 1.6.2: We prove Theorem 1.6.2. Thus, if p=2, then either k=k or (M,φ) has no integral slopes.… | 1.6.2, 1.4.3, 3.1.4, 6.4.6, 1.2.1, 2.8.1 | ABSENT |  | ST-7 |
| 6.5.2 | 2557–2565 | para | ≈ Complements on Hodge cycles: For the rest of this Chapter we will consider the case when k=F and (M,F^1,φ,~ G)… | 6.3.4 ; De5, Prop. 2.9 and Thm. 2.11 | ABSENT |  | ST-7 |
| 6.5.3 | 2566–2578 | proof | ≈ Proof of 1.6.3; (a): Let (~ M,~ F^1,~φ,~ G_W(k_1)) be the Shimura filtered F-crystal over k_1 attached natural… | 1.6.3, 3.2.1, 6.1.2, 2.3.6, 4.1.4, 6.5.2 ; De5; Ta2; Wi, p. 513; De2, Thm. 4.7 | ABSENT |  | ST-7 |
| 6.5.4 | 2579–2580 | proof | ≈ Proof of 1.6.3; (b): We check the statement 1.6.3; (b). As c_F is an endomorphism of (M,φ,~ G), it is also an … | 1.6.3, 1.3.7, 1.2.1 | ABSENT |  | ST-7 |
| 6.5.5 | 2581–2607 | para | ≈ Condition W: . We use the notations of the first paragraph of Theorem 1.6.3; (c) in order to define the condit… | 1.6.3, 2.8.7, 6.2, 2.8.4, 6.2.1, 6.2.6, 6.5.3, 2.5.3 ; BO, Thm. 1.3; Fa2, beginning of 6; Ta2, Thm. 1; Ja, Part II, 13.8 | ABSENT |  | ST-7 |
| 6.5.6 | 2608–2611 | example | ≈ Examples: (a) We check that if w_0 is the identity element, then the condition W for z_0 holds. We take a=1. T… | 6.4.1 | ABSENT |  | ST-7 |
| 6.5.7 | 2612–2620 | proof | ≈ Proof of 1.6.3; (c): We fix an embedding e_K:K↪ C that extends the embedding e_B(F)=e_B(k):B(F)=B(k)↪ C of Sub… | 1.6.3, 6.5.2, 6.5.5, 6.5.3, 6.5.6 | ABSENT |  | ST-7 |
| 6.5.8 | 2621–2636 | proof | ≈ Proof of 1.6.3; (d): We prove Theorem 1.6.3; (d); thus V=W(F). We can assume that m_0=n_0^∈ Ker(N_0(W(k))→ N_0… | 1.6.3, 6.4.1, 1.4.3, 2.8.1, 6.2, 6.2.7, 1.5.1, 1.5.2 | ABSENT |  | ST-7 |
| 7.1 | 2637–2642 | section | ≈ On the Newton polygon N_0: 7.1. On the Newton polygon N_0 For l∈N we have φ_0^l=(_i=1^l σ_k(v)^i(μ_0)(1 p))σ_k… |  ; Mi2, top of p. 504 and Cor. 4.7; Va1, Rm. 5.4.3; Va3, Subsect. 1.6; We1 | - | section heading/overview | ST-7 |
| 7.1.1 | 2643–2646 | prop | ≈ Proposition: We assume that q=1. If p≥ 3 (resp. if p=2) and z is an Sh-canonical lift, then the abelian variet… | 1.4.3, 6.4.6 | ABSENT |  | ST-7 |
| 7.1.2 | 2647–2650 | lemma | ≈ Lemma: If N_0 is a supersingular Newton polygon (i.e., if all its Newton polygon slopes are 1 2), then G_Q is … | 1.5.1 ; De3, axiom (2.1.1.3) | ABSENT |  | ST-7 |
| 7.1.3 | 2651–2652 | example | ≈ Example: We assume that q=2. Thus the Newton polygon slopes of N_0 belong to the set 0,1 2,1. Therefore N_0 is… | 4.1.1, 7.1.1, 7.1.2 | ABSENT |  | ST-7 |
| 7.2 | 2653–2666 | section | ≈ Modulo p interpretation: 7.2. Modulo p interpretation Let n∈N. Let :M→ M be the Verschiebung map of φ. By the … |  | - | section heading/overview | ST-7 |
| 7.2.1 | 2667–2687 | lemma | ≈ Lemma: We assume that there exists an isomorphism j_0:(M,_M,(t_α)_α)~→ (M_1,_M_1,(t_1,α)_α). (a) Then T_n(y) a… | 6.2.1, 2.4.6 | ABSENT |  | ST-7 |
| 7.2.2 | 2688–2693 | cor | ≈ Corollary: We assume that k=k and that (M,φ,~ G) is Sh-ordinary. Let N^0_k(v) be the connected component of N_… | 6.2.8, 1.6.1, 7.2.1, 6.1.5, 4.1.4, 4.1.7, 6.1.4 | ABSENT |  | ST-7 |
| 7.3 | 2694–2695 | section | ≈ Examples on p-ranks: 7.3. Examples on p-ranks |  | - | section heading/overview | ST-7 |
| 7.3.1 | 2696–2697 | example | ≈ Example: We assume that there exists a simple factor G_0 of G^ad_Z_p such that the image of μ_0:G_m→ G_W(k(v))… | 3.4.11, 1.6.1 | ABSENT |  | ST-7 |
| 7.3.2 | 2698–2699 | example | ≈ Example: For the rest of this Section, we will assume that the G_C-module W⊗_Q C is simple. From this assumpti… | 1.5.1, 3.4.4 ; Pi, Prop. 5.12; Pi, Def. 4.1; Pi, Props. 4.6 and 4.7; Ti1, Subsubsect. 3.1.2; DG, Vol. III, Exp. XXIV, Prop. 1.21 | ABSENT |  | ST-7 |
| 7.3.3 | 2700–2721 | prop | ≈ Proposition: We assume that the G_C-module W⊗_Q C is simple. Then the abelian varieties obtained by pulling ba… | 1.6.1 ; Pi, Table 4.2; Bou2, plate I | ABSENT |  | ST-7 |
| 7.3.4 | 2722–2723 | remark | ≈ Remark: If q=q_0, then as we have _B(F)(V_i^1)=_B(F)(V_i^0) for all i∈ I_0, the multiplicity of the Newton pol… |  | ABSENT |  | ST-7 |
| 7.4 | 2724–2727 | section | ≈ On the Sh-ordinary locus O: 7.4. On the Sh-ordinary locus O Let N^O be the open subscheme of N that contains N… |  | - | section heading/overview | ST-7 |
| 7.4.1 | 2728–2733 | thm | ≈ Theorem: If p≥ 3, then N^O is a locally closed subscheme of _O_(v). Proof: The morphism N→_O_(v) is a formal i… | 6.2.7, 6.5.2, 6.5.3, 3.1.1 | ABSENT |  | ST-7 |
| 7.5 | 2734–2742 | section | ≈ Example for U-ordinariness: 7.5. Example for U-ordinariness We consider the case when f:(G_Q,X)↪ (GSp(W,ψ),S) … | 1.5.2, 4.3.5 | - | section heading/overview | ST-7 |
| 7.5.1 | 2743–2761 | prop | ≈ Proposition: There exist W(F)-valued points z(W(F)) whose attached Shimura filtered F-crystals are isomorphic … | 2.4, 4.2, 2.4.1, 1.5.1, 1.5.5, 8.1.5, 6.1.5, 1.4.1 ; Ha, Lem. 5.5.3; Va3, Cor. 3.3.3 | ABSENT |  | ST-7 |
| 7.5.2 | 2762–2770 | remark | ≈ Remark: Proposition 7.5.1 and its proof apply also to the case when the role of SL_2^3 is replaced by the one … | 7.5.1, 4.3.5, 1.6, 8.1, 8.2, 1.6.1 | ABSENT |  | ST-7 |
| 8.1 | 2771–2774 | section | ≈ Applications to a conjecture of Milne: 8.1. Applications to a conjecture of Milne In this Section we will assu… |  ; Va3, Conj. 5.6.6 | - | section heading/overview | ST-8 |
| 8.1.1 | 2775–2781 | conj | Conjecture (Milne): isomorphism of crystalline and étale tensors over W(k) |  ; Mi2, 4, pp. 511--512; Va3, Conj. 5.6.6 | ABSENT |  | ST-8 |
| 8.1.2 | 2782–2795 | para | ≈ Simple properties: (a) To prove Conjecture 8.1.1 it is enough to show that there exists a faithfully flat, com… | 8.1.1, 6.2.8, 6.1.5, 1.6.1, 6.1.6, 1.4.1, 1.4.4, 7.2 | ABSENT |  | ST-8 |
| 8.1.3 | 2796–2801 | fact | ≈ Fact: If p≥ 3 and q=1, then Conjecture 8.1.1 holds for (f,L,v). Proof: We can assume that z(W(k)) is an Sh-can… | 8.1.1, 8.1.2, 7.1.1, 6.1 ; Fa2, 6; BM, Cor. 2.2.4 | ABSENT |  | ST-8 |
| 8.1.4 | 2802–2813 | para | ≈ A relative context: We consider now the following situation. We assume that f:(G_Q,X)↪ (GSp(W,ψ),S) factors th… | 8.1.1 | ABSENT |  | ST-8 |
| 8.1.5 | 2814–2833 | thm | Conjecture 8.1.1 holds under conditions 8.1.4 (i),(ii) | 8.1.4, 8.1.1, 8.1.2, 6.1.5, 2.3.10, 4.3.2, 6.1.7, 6.1.8 ; Ti2, end of Subsect. 2.5; DG, Vol. III, Exp. XXII, Cor. 4.3.2; Ja, Part I, 10.4; Va3, Prop. 3.1.2.1 a); Ja, Part I, 10.9 | ABSENT |  | ST-8 |
| 8.1.6 | 2834–2842 | remark | ≈ Remarks: (a) There exists a variant of the Case B of the proof of Theorem 8.1.5 which uses the fact that every… | 8.1.5, 8.1.4, 8.1.2, 6.1.9, 8.1.1 ; De5, 1 and 2; Va3, Lem. 3.3.2; Va3, Rm. 3.4.6 and Cor. 3.4.7; Gr1, Thm. (9.7.7) | ABSENT |  | ST-8 |
| 8.1.7 | 2843–2858 | para | ≈ On applying 8.1.5: The usefulness of Conjecture 8.1.1 stems from its motivic aspect that will be used in futur… | 8.1.5, 8.1.1, 1.9, 8.1.4, 2.3.11, 1.5.1, 1.5.5, 6.1.5 ; Va3, Rm. 4.3.12; Ko2; Ko2, Lem. 7.2; Ja, Part I, 10.9 | ABSENT |  | ST-8 |
| 8.1.8 | 2859–2860 | thm | ≈ Theorem: If conditions 8.1.7 (i) to (iii) hold, then Conjecture 8.1.1 holds for (f,L,v). | 8.1.7, 8.1.1 | ABSENT |  | ST-8 |
| 8.1.9 | 2861–2862 | example | ≈ Example: Let (G_Q^ad,X^ad) be a simple, adjoint Shimura pair of A_n, B_n, C_n, D_n^H, or D_n^R Shimura type; s… | 1.5.6, 2.3.8, 8.1.7, 8.1.1, 8.1.8 ; Va3, Subsects. 6.5 and 6.6.5; DG, Vol. III, Exp. XXII, Cor. 4.3.2 | ABSENT |  | ST-8 |
| 8.1.10 | 2863–2864 | remark | ≈ Remark: Subsections 8.1.2 to 8.1.9 are far from a complete proof of Conjecture 8.1.1. But they form the simple… | 8.1.2, 8.1.9, 8.1.1 ; Ko2, Lem. 7.2; Va7; Va8 | ABSENT |  | ST-8 |
| 8.2 | 2865–2876 | section | ≈ Applications to integral canonical models: 8.2. Applications to integral canonical models We consider a standa… | 2.3.12, 2.3.9 ; Ti2, Subsubsects. 1.10.2 and 3.8.1; DG, Vol. III, Exp. XXII, Cor. 4.3.2; Mi1, Lem. 4.12; De2, Cor. 5.4 | - | setup: normalization N1 of N in Sh(G1,X1)/H1,p; conditions (i)-(iii) | ST-8 |
| 8.2.1 | 2877–2882 | lemma | Map of 0-dim Shimura pairs with torus kernel T1: s_{2,p} surjective on B(F)-points (reciprocity + CFT) |  ; De2, Cor. 5.4; Mi2, Lem. 4.10; Mi1, 1, pp. 163--164; Lan, Ch. XI, 4, Thm. 4 | HYPOTHESIS | GSTTorusLiftData.reciprocity_unramified_lift; torusSpecialPoint_lifts_over_BF (Conditional/GSTCanonicalLiftDensitySupplier.lean) — the "theorem" is a projection of the supplied lift field; class field theory/reciprocity not formalized | ST-8 |
| 8.2.2 | 2883–2886 | prop | Im(N1(W(F)) → N(F)) is Zariski dense in N_{k(v)} | 1.6.1, 1.6.3, 1.5.1, 8.2.1 ; Va3, Lem. 3.1.3 | HYPOTHESIS | GSTCanonicalLiftReductionsDense.of_GST82 (Conditional/GSTCanonicalLiftDensitySupplier.lean) — one-line monotonicity from the supplied density of the ordinary locus (ledger calls it "logical assembly Verified") | ST-8 |
| 8.2.3 | 2887–2892 | cor | p ≥ 3, ∣Z(G^sc)∣ a power of 2 ⇒ N1 with G1(A_f^(p))-action is an ICM of (G1,X1,H1,p,v) | 8.2.2, 1.5.3 ; Va3, Defs. 3.2.3 6) and 3.2.6; Va3, Rm. 6.2.3.1; Mi1, Lem. 4.13; Va3, Lem. 3.3.2; Va3, Lem. 6.8.1 | HYPOTHESIS | gst_corollary_8_2_3 (Conditional/GSTProEtaleAndDnHApplication.lean, bare-Prop modus ponens); finite-level kernel gst_preabelian_finiteLevel_from_GST82 (Conditional/GSTCanonicalLiftDensitySupplier.lean) — finite-level étaleness PROVED? given ZariskiNagataPurityConsequence (purity proved only for free B and local dim 2: affinePurityInput_of_basis/_of_normal_dim_two, Conditional/ZariskiNagataPurityDischarge.lean), CanonicalWittLiftGeometry and descent package; inverse limit, smoothness, EP via Va3 3.2.3.1 5) not connected | ST-8 |
| 8.2.4 | 2893–2898 | para | Applications to [Va3]: normalization of N_{O(v2)} in Sh(G2,X2)/H2p is pro-étale over open-closed part and an ICM; completes D_n^H, n ≥ 4, p ≥ 5 | 8.2.3, 8.2 ; Va3; Va3, Rm. 3.2.7 10); Va3, Lem. 6.2.3; Va6, Prop. 2.4.3; Va3, Thm. 6.1.2* | KNOWN-ISSUE | GST824IntermediateDatum, gst_section_8_2_4_residual_DnH (Conditional/GSTProEtaleAndDnHApplication.lean); gst_8_2_4_preabelian_transfer_sourceFaithful (Conditional/FiniteLevelOfICM.lean) — HYPOTHESIS-level (transfer theorem is an input); routes through Va3 6.2.3 whose Lean package carries the false 3.2.3.1 6) descent field | ST-8 |
| 8.2.5 | 2899–2928 | remark | Remark: DVR-only approaches to [Va3 6.1.2*] are pointless; [Mo, 3.10, 3.18, 3.22, 3.23] incorrect | 1.1, 9.1, 9.2, 9.4, 9.8, 1.6, 9.3, 9.5 ; Va3, Thm. 6.1.2*; Va3, Subsect. 6.2.7; Mo, Prop. 3.22; Va3, Subsect. 6.8; Va3, Subsubsect. 6.8.6 | - | critique of [Mo]; no claim to formalize | ST-8 |
| 9.1 | 2929–2939 | section | ≈ Generalization of the property 1.1 (f): 9.1. Generalization of the property 1.1 (f) We have P_~ G^-(φ) ~ Q, cf… | 1.1, 4.3.1, 2.3.3, 2.6.4 ; Fo1, Ch. III, Prop. 6.1 iii) | - | section heading/overview | ST-9 |
| 9.1.1 | 2940–2944 | lemma | ≈ Lemma: For s∈ S(1,c+1) there exists a unique p-divisible subgroup D(z)_W(k)^(s) of D(z)_W(k) whose special fib… | 4.1.4, 2.6.4, 1.2.1 | ABSENT |  | ST-9 |
| 9.1.2 | 2945–2967 | prop | ≈ Proposition: There exists a decreasing Newton polygon slope filtration 0=D(z)^(c+1)↪ D(z)^(c)↪↪ D(z)^(2)↪ D(z)… | 2.4.4, 2.8.5, 1.2.1, 1.4.3, 2.8.1, 1.1 ; Fa2, Thm. 10; BM, Prop. 1.3.3; BM, Thm. 4.1.1 | ABSENT |  | ST-9 |
| 9.1.3 | 2968–2971 | cor | ≈ Corollary: The connection _0 on M⊗_W(k) R_0 is of the form _triv^R_0+_0, where _0∈ u^-⊗_W(k)(⊕_i=1^d R_0dw_i) … | 2.8.4, 6.2.2, 9.1.2 | ABSENT |  | ST-9 |
| 9.1.4 | 2972–2975 | prop | ≈ Proposition: The direct sum F(z)^(0)_W(k):=⊕_s=1^c F(z)^(s)_W(k) is isomorphic to the unique cyclic p-divisibl… | 4.1.1, 6.3.3, 2.8.1 | ABSENT |  | ST-9 |
| 9.1.5 | 2976–2978 | para | ≈ Two Witt rings: Let RP be the p-adic completion of the commutative W(k)-algebra obtained from R by adding the … |  | ABSENT |  | ST-9 |
| 9.1.6 | 2979–2992 | prop | ≈ Proposition: The principally quasi-polarized p-divisible group (m_R^*(D,_D))_RP/pRP is constant i.e., it is is… |  ; BM, Thm. 4.1.1 | ABSENT |  | ST-9 |
| 9.1.7 | 2993–3005 | para | ≈ On F: _0. In this Subsection we make explicit the construction of the morphism F_0:Spec(R^PD)→ Spec(R_0^PD) of… | 6.4.2, 6.2.6, 6.2.7, 6.2.1 | ABSENT |  | ST-9 |
| 9.2 | 3006–3032 | section | ≈ Generalization of the property 1.1 (g): 9.2. Generalization of the property 1.1 (g) Let V be a finite, discret… | 1.1, 6.1.5, 9.1.4, 2.8.2, 6.1.7.1, 2.3.12, 2.3.8 ; Wi, Prop. 4.2.3 | - | section heading/overview | ST-9 |
| 9.2.1 | 3033–3039 | prop | ≈ Proposition: There exists a connected, solvable, smooth, closed subgroup scheme W_~ z of G_Z_p such that the i… | 2.3.12 ; Wi, Prop. 4.2.3 | ABSENT |  | ST-9 |
| 9.2.2 | 3040–3049 | lemma | ≈ Lemma: We recall that z is a Sh-canonical lift. We have: (a) The group S_z,Q_p is a torus. (b) If p≥ 3 or if p… | 4.3.2, 6.1.9, 6.1.7.1, 2.3.12 ; Wi, Prop. 4.2.3 | ABSENT |  | ST-9 |
| 9.3 | 3050–3055 | section | ≈ Basic notations and definitions: 9.3. Basic notations and definitions We now include few notations, definition… | 5.3 | - | section heading/overview | ST-9 |
| 9.3.1 | 3056–3061 | def | ≈ Definition: By a formal group on Cris(Spec(k)/Spec(W(k))) we mean a contravariant functor Cris(Spec(k)/Spec(W(… | 2.8.6 | ABSENT |  | ST-9 |
| 9.3.2 | 3062–3068 | example | ≈ Example: We recall that we identify Spec(R_0) with the spectrum of the local ring of the completion of N_0 alo… | 6.2.1 | ABSENT |  | ST-9 |
| 9.3.3 | 3069–3083 | notation | ≈ Extra notations: Let D_y:=Spf(R) be the formal scheme defined by the completion R of the local ring of y in N_… | 5.1.1, 9.2.1, 6.3.1, 5.3, 5.4, 1.7 | ABSENT |  | ST-9 |
| 9.3.4 | 3084–3089 | para | ≈ On F: _0^f. Let z_i(W(k)). Let n_i∈ Ker(N_0(W(k))→ N_0(k)) be the unique element such that the Shimura filtere… | 6.4.1, 6.4.2 | ABSENT |  | ST-9 |
| 9.4 | 3090–3153 | section | Theorem: canonical formal Lie group structures on formal neighbourhoods of Sh-ordinary points | 6.4.3, 9.3.2, 6.3.1, 1.6, 2.7, 3.6.1, 9.1.3, 9.1.1 ; Gr1, Thm. (8.12.6); BM, Prop. 1.3.3; BM, Thm. 4.1.1 | - | section heading/overview | ST-9 |
| 9.5 | 3154–3158 | section | ≈ Complements: 9.5. Complements In this Section we include different complements to Section 9.2 and to Theorem 9… | 9.2, 9.4, 5.2.2, 5.4, 5.3.1 | - | section heading/overview | ST-9 |
| 9.5.1 | 3159–3167 | prop | ≈ Proposition: Let m_0(1) be the multiplicity of the Newton polygon slope 1 of (Lie(G_W(k(v))^ad),φ_0) (equivale… | 1.6.2, 6.4.6, 9.3.4, 5.3.3, 1.2.1, 6.3.1, 5.1.3 | ABSENT |  | ST-9 |
| 9.5.2 | 3168–3213 | remark | ≈ Simple facts and remarks: (a) The following five statements are equivalent: (i) we have N_0=U_~ G^-(φ); (ii) a… | 6.3.1, 7.1, 3.4.7, 3.6.3, 5.2.7, 1.2.5, 9.5.1, 9.4 ; He, Ch. X, 6, Table V; Zi1; RZ; Ko2; Va7, Thm. 1.2 | ABSENT |  | ST-9 |
| 9.6 | 3214–3219 | para | ≈ Ramified valued points: Let V and K be as in Section 9.2. Let e_V, Re_V, Ie_V, Spf(Re_V), _Re_V, and d_V:Spf(V… | 9.2, 2.8.7, 9.4, 6.2, 6.5.5 | ABSENT |  | ST-9 |
| 9.6.1 | 3220–3248 | prop | ≈ Proposition: There exists a unique element n_i∈ N_0(Re_V[1 p]) such that we have J_i(F^1_i,Re_V[1 p])=n_i(F^1⊗… | 6.2.1, 6.2.6, 9.1.3, 9.1.7, 3.1.2, 2.8.7, 6.4.2 ; De4, Formula (1.1.3.4); Fa2, 7 | ABSENT |  | ST-9 |
| 9.6.2 | 3249–3251 | def | ≈ Definition: We refer to [Fo3] for filtered modules over K. Let c_V:Spec(V)↪ Spec(Re_V) be as in Subsection 2.8… | 2.8.7 ; Fo3 | ABSENT |  | ST-9 |
| 9.6.3 | 3252–3259 | remark | ≈ A formula: We assume that I_0≤ 1. The following formula implied by (49) n_3,K=n_1,Kn_2,K (50) is the rational … | 1.6.3, 9.6.1 | ABSENT |  | ST-9 |
| 9.6.4 | 3260–3265 | cor | ≈ Corollary: We assume that k=F. We use the notations and the assumptions of the first paragraph of Theorem 1.6.… | 1.6.3, 6.5.5, 6.5.6, 9.2, 9.6.1 | ABSENT |  | ST-9 |
| 9.6.5 | 3266–3282 | cor | ≈ Corollary: We use the notations of Section 9.2, with ~ z(V) replaced by either ~ z_1(V) or z(W(k)). Let n_1,K … | 9.2, 9.2.2, 9.1.2, 4.1.5, 4.1.6, 9.4, 9.6.3, 5.3.3 ; Bo, Ch. V, Thm. 19.2 | ABSENT |  | ST-9 |
| 9.6.6 | 3283–3286 | remark | ≈ Remarks: (a) Both Corollary 9.6.5 (c) and the part of the proof of Corollary 9.6.5 that involves p-adic Galois… | 9.6.5, 1.6.3 | ABSENT |  | ST-9 |
| 9.7 | 3287–3294 | para | ≈ A functorial property: One can list many functorial properties of the formal Lie groups of Theorem 9.4. They a… | 9.4, 5.4.1, 1.4.3, 4.3.2 | ABSENT |  | ST-9 |
| 9.7.1 | 3295–3312 | prop | ≈ Proposition: We assume that the Newton polygons N_0 and N_0^ are equal. Then the formal morphism h_y:D_y→D_y^ … | 6.2, 6.2.7, 9.3.4, 9.4, 6.4.3, 5.4.1 | ABSENT |  | ST-9 |
| 9.8 | 3313–3316 | section | ≈ Four operations for the case I_0≥ 2: 9.8. Four operations for the case I_0≥ 2 In this Section we describe the … | 2.8.6 | - | section heading/overview | ST-9 |
| 9.8.1 | 3317–3326 | para | ≈ The set ~ J: Let ~ T be a maximal torus of ~ G such that (M,F^1,φ,~ T) is an Sh-canonical lift, cf. Subsection… | 4.3.2, 6.3.1 | ABSENT |  | ST-9 |
| 9.8.2 | 3327–3334 | remark | ≈ Operation I: canonical formal subschemes of D_y: We can assume that for each element j∈ ~ J the Frobenius lift… | 9.3.2, 9.3.3 | ABSENT |  | ST-9 |
| 9.8.2.1 | 3335–3338 | lemma | ≈ Lemma: There exist natural isomorphisms (D_j,W(k)^+)^t~→ D_j,W(k)^-. Proof: We consider a direct sum decomposi… | 5.2.1, 5.4, 5.2.4 | ABSENT |  | ST-9 |
| 9.8.2.2 | 3339–3342 | remark | ≈ Standard formal closed embeddings: Let ~ J_2:=(j_1,j_2)∈ ~ J^2∣U^-_j_1 U^-_j_2. Let (j_1,j_2)∈ ~ J_2. As U^-_j… | 9.8.1 | ABSENT |  | ST-9 |
| 9.8.2.3 | 3343–3354 | thm | ≈ Theorem: Let j∈ ~ J be an element for which the following condition holds: (i) the group scheme U^-_j is commu… | 9.4 | ABSENT |  | ST-9 |
| 9.8.3 | 3355–3356 | remark | ≈ Operation II: quotient formal subschemes: Let (j_1,j_2)∈~ J_2. As n_0,j_1 is a direct summand of n_0,j_2, the … |  | ABSENT |  | ST-9 |
| 9.8.3.1 | 3357–3359 | step | ≈ Partial sections: Let j_3∈ ~ J be such that u_j_1^-⊕ u_j_3^- is a direct summand of u_j_2^-. Thus also n_0,j_1… |  | ABSENT |  | ST-9 |
| 9.8.3.2 | 3360–3368 | thm | ≈ Theorem: Let (j_1,j_2)∈~ J_2. We assume that the quotient group scheme U^-_j_2/U^-_j_1 is commutative and that… | 9.4 | ABSENT |  | ST-9 |
| 9.8.4 | 3369–3381 | remark | ≈ Operation III: actions by formal Lie groups: For j∈ ~ J, let Z(U_j) be the maximal flat, closed subscheme of U… | 9.8.2.3, 6.2.2, 6.2.4 ; Fa2, Thm. 10 | ABSENT |  | ST-9 |
| 9.8.4.1 | 3382–3401 | thm | ≈ Theorem: We assume that (j_1,j_2)∈ Z(~ J_2) and that the condition 9.8.2.3 (i) holds for j_1. Then ~ t_j_1× j_… | 9.8.2.3, 9.1.7, 6.4.3, 9.3.4, 6.4.5 | ABSENT |  | ST-9 |
| 9.8.5 | 3402–3403 | remark | ≈ Remark: One can get a slightly more general form of Theorem 9.8.4.1 by combining Theorems 9.8.3.2 and 9.8.4.1. | 9.8.4.1, 9.8.3.2 | ABSENT |  | ST-9 |
| 9.8.6 | 3404–3408 | remark | ≈ Operation IV: bilinear commutating formal morphisms: Let ~ J_3:=(j_1,j_2,j_3)∈ ~ J^3∣0≠ [u_j_1^-,u_j_2^-]⊂eq u… | 9.8.2.3 | ABSENT |  | ST-9 |
| 9.8.7 | 3409–3437 | example | ≈ Example: Let n∈N. We assume that (G_Q^ad,X^ad) is a simple, adjoint Shimura pair of D_^H type (≥ 4) and that G… | 3.4, 3.4.4, 6.3.1, 3.4.3, 3.4.8, 3.6.3, 3.4.5, 9.8.1 ; Se1, p. 186 and Cor. 2 of p. 182 | ABSENT |  | ST-9 |
