# Preabelian Va3–GST source-closure audit

## 1. Source identity and historical correction

Sources are identified here by title/arXiv/section, not by unstable bibliography labels.

* **Va3 in this audit:** Adrian Vasiu, *Integral canonical models of Shimura varieties of preabelian type*, arXiv:math/0307098v1, §6.8 (the corrected 2003 preabelian paper, repository file `arXiv-math0307098v1.gz`).
* **GST:** Adrian Vasiu, *Generalized Serre–Tate Ordinary Theory*, arXiv:math/0208216v4, §8.2 (repository file `GST_src/ST.tex`). In this work `[Va3]` refers to the corrected preabelian paper.

The corrected 2003 preabelian paper itself leaves the final noncompact residual cases to `[Va2]` or `[Va3]`. The later GST §8.2 explicitly supplies the density theorem and applies it to prove the postponed result in the `D_n^H` cases. Therefore the remaining issue is not the absence of a proposed supplier theorem. It is formal reconstruction of the precise GST supplier chain and its external inputs.

The announced toroidal-compactification paper is **not needed** for the GST criterion-(b) completion of the residual `D_n^H` cases. Compactification supplies a separate criterion-(a) route (Va3 Criteria 6.8.2(a), Remark 6.8.4, and Fact 6.8.5).

Status vocabulary: **Verified** = represented by a proved Lean theorem at the indicated abstraction; **Conditional-standard** = precise named standard input; **Source-specific-open** = precise Vasiu/Shimura input not itself proved; **Missing-interface** = no faithful Lean interface yet.

## 2. Sentence-by-sentence ledger

The TeX sources place long paragraphs on single physical lines. “Line range” below is therefore the exact repository physical line; semicolon-separated rows split its individual mathematical sentences/clauses.

### Va3 Lemma 6.8.1 and proof — arXiv:math/0307098v1

| Exact line(s) | Assertion | Earlier result invoked | Current Lean declaration | Status |
|---|---|---|---|---|
| 5359–5360 | If every connected component of the lower special fibre receives the reduction of a `V₀`-valued point upstairs, then the normalization is pro-étale over its open-and-closed image. | Fact immediately before 6.8.1 (component quotient by bounded 2-primary profinite group) | finite-level affine core `gst_preabelian_finiteLevel_sourceDerived`; pro-system conclusion isolated as `GSTProEtaleSystemData` / `gst_corollary_8_2_3` | Conditional-standard at pro-level; finite-level kernel Verified |
| 5363–5364 | Reduce, using the preceding Fact, to excluding a non-étale degree-two normalization of `R=V₀[[x₁,…,x_d]]` whose generic fibre is étale and whose normalization has a section to `V₀`. | preceding 16-torsion/pro-2 component Fact | `sectioned_quadratic_normalization_isEtale` and downstream completed-local chain | Verified in substantial affine/completed-local detail |
| 5366 | A degree-two generic cover is Kummer, `x²=z`, over the UFD `R[1/p]`. | UFD/Kummer theory | completed quadratic-stage data and Kummer lemmas | Conditional-standard packages plus Verified Kummer deduction |
| 5366–5367 | Non-étaleness lets one normalize to `z=p z₁` with `z₁∈R×`. | UFD valuation parity | `kummer_specialization_forces_exponent_zero`, completed quadratic comparison | Verified at the local valuation level |
| 5367 | Such a ramified equation is incompatible with a section to `V₀`. | valuation of a specialized square | sectioned quadratic normalization theorem | Verified |
| 5370 | The same mechanism extends from degree two to solvable Galois covers of degree prime to `p`, by reduction to Kummer extensions. | Va3 proof of Prop. 3.4.1, Step (a) of 3.4.5.1 | global two-group tower plus verified adjacent-stage propagation; present endpoint specialized to 2-primary case | Verified for the represented two-group tower; broader prime-to-`p` claim not claimed |

### Va3 Criteria 6.8.2(b)

| Exact line(s) | Assertion | Earlier result invoked | Current Lean declaration | Status |
|---|---|---|---|---|
| 5372–5377 | The hypothesis of Lemma 6.8.1 holds if reductions of `K₀`-valued special points are dense in the special fibre. | topological fact that a dense subset meets each component | `wittLift_meets_minimalPrimeComponent`; `Foundations.dense_meets_irreducibleComponent` | Verified |
| 5381 | Criterion (b) is checked from special-point theory. | `[Mi4, 4.12]`, Va3 §§2.7–2.8, promised `[Va2]` | replaced by the later explicit GST supplier chain below | Superseded by explicit later source |
| 5383 | `[Va2]` proves criterion (b), citing its 1.6.1 and density near 1.6.2. | work later represented by GST Theorem 1.6.1 and §8.2 | `GSTCanonicalLiftDensityData`, `GSTCanonicalLiftReductionsDense.of_GST82` | Source-specific-open inputs, Verified logical assembly |

### GST Proposition 8.2.2 — `GST_src/ST.tex`

| Exact line(s) | Assertion | Earlier result invoked | Current Lean declaration | Status |
|---|---|---|---|---|
| 2883 | The image of upper-normalization Witt points in the lower special fibre is Zariski dense. | proof rows below | `GSTCanonicalLiftReductionsDense.of_GST82` | Verified logical assembly |
| 2885, sentence 1 | It suffices to lift every Sh-canonical lift because their reductions are dense. | GST Theorem 1.6.1, density part | `ordinaryLocusDense`, `canonicalLift_exists`; `gst82_ordinary_subset_wittReductions` | Source-specific-open premises; assembly Verified |
| 2885, sentences 2–5 | Embed `B(F)` in `ℂ`; the canonical lift has CM, so its Mumford–Tate group `T₃` is a torus and defines a special subdatum. | GST Theorem 1.6.3(a) | `canonicalLift_hasCM`, `GenericSpecialPoint` | Source-specific-open |
| 2885, sentences 6–7 | Pull `T₃` back to `T₂⊂G₁`; the unique lift `h₂` factors through `T₂`. | `X₁≅X` and upper-group construction | `torusLift` plus explicit torus objects in `GSTTorusLiftData` | Source-specific-open |
| 2885, sentences 8–9 | Prime-to-`p` adelic surjectivity and translation place the generic point on the lower torus Shimura variety. | GST §1.5.1 | torus-lift interface, rational/local compatibility fields | Source-specific-open |
| 2885, sentences 10–13 | `T₁` extends and splits unramifiedly; its reflex field, and hence the relevant composite reflex field, is unramified over `p`. | corrected preabelian Lemma 3.1.3 | `localHyperspecialCompatibility`, `rational_local_doubleCoset_identification` | Source-specific-open |
| 2885, sentence 14 | The lower point may therefore be viewed after the required reflex-field base change. | preceding unramifiedness | domain of `reciprocity_unramified_lift` | Source-specific-open |
| 2885, sentence 15 | Lemma 8.2.1 lifts the torus point through the upper torus datum. | GST Lemma 8.2.1 | `torusSpecialPoint_lifts_over_BF` | Verified from named class-field input |
| 2885, sentences 15–16 | The lifted generic point lies on `M₁`, extends to a Witt point of the normalization, and maps to the original canonical lift. | normalization/extension property | `normalization_extension`, `extension_lies_over_canonical` | Source-specific-open premises; assembly Verified |
| 2885, final sentence | Hence every canonical reduction lies in the upper image, which is dense. | Theorem 1.6.1 | `gst82_ordinary_subset_wittReductions`, `GSTCanonicalLiftReductionsDense.of_GST82` | Verified |

### GST Corollary 8.2.3

| Exact line(s) | Assertion | Earlier result invoked | Current Lean declaration | Status |
|---|---|---|---|---|
| 2887 | Under a standard Hodge situation, `p≥3`, and 2-power center order, `M₁` with its prime-to-`p` action is the integral canonical model. | proof rows below | `gst_corollary_8_2_3` | Verified logical assembly, conditional premises |
| 2889, sentence 1 | Each complex component upstairs is a profinite Galois cover downstairs with bounded 2-primary torsion. | corrected preabelian Remark 6.2.3.1 | global `TwoGroupTower`/finite Galois data at finite level; pro version is a field of `GSTProEtaleSystemData` | Source-specific-open at pro-level |
| 2889, sentence 2 | The upper complex model surjects onto the lower. | Milne Lemma 4.13 | represented inside system/component hypotheses | Source-specific-open |
| 2889, sentences 3–4 | Prime-to-`p` action is transitive on components and Proposition 8.2.2 supplies points; components are geometrically connected. | corrected preabelian Lemma 3.3.2; GST Prop. 8.2.2 | density supplier plus global tower hypotheses | Source-specific-open component theorem |
| 2889, sentence 5 | Va3 6.8.1 excludes a sectioned non-étale quadratic normalization of the complete local ring. | Va3 Lemma 6.8.1 | completed-local quadratic/first-bad-stage chain | Verified in substantial detail |
| 2889, sentence 6 | Therefore the morphism is pro-étale above every lifted Witt point. | preceding local algebra and pro-2 tower | finite-level `gst_preabelian_finiteLevel_from_GST82`; pro transition remains explicit | Verified finite-level; Conditional-standard pro assembly |
| 2889, sentence 7 | Purity plus density globalizes pro-étaleness. | `[Gr2, Exp. X, Thm. 3.4(i)]`; GST Prop. 8.2.2 | `ZariskiNagataPurityConsequence`; `gst_preabelian_finiteLevel_from_GST82`; `gst_corollary_8_2_3` | Conditional-standard purity; assembly Verified |
| 2889, sentence 8 | A pro-étale cover of the regular formally smooth lower model is regular and formally smooth. | GST Definition 1.5.3 / standard étale geometry | `lowerRegularFormallySmooth`, `regularSmooth_of_proEtale` parameter | Conditional-standard |
| 2891, sentences 1–2 | Choose finite-type lower quotient; the upper quotient exists as its normalization. | corrected preabelian proof of Proposition 3.4.1 | `finiteLevelQuotientsExist` | Source-specific-open/global quotient fact |
| 2891, sentences 3–4 | The upper quotient is étale over the lower quotient; smaller compact-open transitions are étale. | pro-étale system | `finiteLevelQuotientsSmoothFiniteType`, quotient implication of `gst_corollary_8_2_3` | Conditional-standard |
| 2891, sentence 5 | Consequently the upper object is a smooth integral model. | definitions of Milne/Va3 | final implication in `gst_corollary_8_2_3` | Verified assembly |
| 2891, sentences 6–7 | The extension property ascends; hence this is the integral canonical model. | corrected preabelian Remark 3.2.3.1(5) | `extensionPropertyAscends`, `integralModel_of_properties` parameter | Source-specific-open descent premise; assembly Verified |

### GST §8.2.4

| Exact line(s) | Assertion | Earlier result invoked | Current Lean declaration | Status |
|---|---|---|---|---|
| 2893, sentences 1–2 | Continue with `p≥3`, 2-power center; this includes the listed classical types, among them `D_n^H`. | center computation | range parameters/interface | Source-specific-open group fact |
| 2893, sentences 3–5 | Start with a map of Shimura data having derived isogeny, unramified local group, compatible hyperspecials, and a prime over `v`. | source setup | `GST824IntermediateDatum.finiteMapWithDerivedIsogeny`, `.compatibleHyperspecialSubgroups` | Missing concrete Shimura objects; faithful interface present |
| 2893, sentence 6 | Choose an intermediate upper datum whose derived group equals that of the target. | corrected preabelian Remark 3.2.7(10) | `.intermediateDatumExists`, `.intermediateHasSameDerivedGroup` | Source-specific-open named input |
| 2895, sentence 1 | Target normalization is a pro-étale cover of an open-and-closed lower subscheme and is its integral canonical model. | claim proved next | conclusion of `gst_section_8_2_4_residual_DnH` | Verified assembly |
| 2895, sentence 2 | Transfer follows from `M₁→M` pro-étale, reflex-field inclusion, and equality of derived groups. | corrected preabelian Lemma 6.2.3 or Va6 Prop. 2.4.3 | `targetFromIntermediate` named interface | Source-specific-open |
| 2897, sentence 1 | This proves the postponed theorem for the listed types. | preceding claim | narrow application theorem; no arbitrary-preabelian broadening | Conditional on named inputs |
| 2897, sentence 2 | In particular it completes residual `D_n^H`, `n≥4`, at primes of characteristic at least 5. | Va3 §§1.4, 6.1.2.1, 6.4.2, 6.8.0 | `GSTResidualDnHCompletion`; `gst_section_8_2_4_residual_DnH` with explicit bounds | Verified logical assembly |

## 3. GST Lemma 8.2.1 dependency audit

GST source lines 2877–2881 prove surjectivity on `B(F)`-points in four stages: torus rational/local surjectivity; the double-coset identification (33), using `T₁(Q_p)=T₁(Q)T₁,p`; descent of a `B(F)` point to a finite field `F`; and reciprocity/class field theory producing an abelian lift unramified over `p`, which already lies in `B(F)` because it has no finite unramified extensions. `GSTTorusLiftData` names all these data and leaves only `reciprocity_unramified_lift` as the external arithmetic theorem. `torusSpecialPoint_lifts_over_BF` derives exactly the needed point-lifting conclusion. It does not say that every canonical lift lies on the upper normalization.

## 4. `CanonicalWittLiftGeometry` field audit

This structure is **too broad as a GST Proposition 8.2.2 supplier**: it is actually a bundle for the downstream Va3 §6.8.1 completed-local branch argument, not the GST density theorem. It remains used by the verified finite-level kernel, while `GSTCanonicalLiftDensityData` now replaces it on the supplier side.

| Field | Classification | Reason |
|---|---|---|
| `coverLift` | supplied by GST Proposition 8.2.2 | Upper-normalization Witt point; now logically obtained through CM → torus lift → normalization extension in the supplier interface. |
| `CompletedBase` | derived from standard henselian algebra | Carrier of the completed strict-henselian local base. |
| `completedBaseCommRing` | derived from standard henselian algebra | Typeclass packaging only. |
| `completedBaseData` | derived from standard henselian algebra | Completion/localization/Witt evaluation package; concrete geometric realization remains nontrivial. |
| `completedEvaluation_restricts` | derived from Va3 §6.8.1 local algebra | Identifies the completed evaluation with the selected Witt section. |
| `positiveStageDecomposition` | derived from standard henselian algebra | Finite algebra decomposition after henselian base change. |
| `localBranchComparison` | still genuinely source-specific | Connects the actual normalization branch to the selected completed factor. |
| `relativeData` | derived from the global two-group tower | Adjacent index-two stages and relative standard data. |
| `strictHenselianTriviality` | derived from standard henselian algebra | Finite étale algebras over a strict henselian local base split. |
| `quadraticBaseData` | derived from Va3 §6.8.1 local algebra | UFD/uniformizer/Kummer quadratic setup. |
| `localizationInvariant` | unnecessarily bundled | Narrow standard localization theorem package, not canonical-lift geometry. |
| `tameInvariant` | unnecessarily bundled | Standard invariant theorem package, not canonical-lift geometry. |
| `productLocalization` | derived from standard henselian algebra | Localization commutes with finite products/stage factors. |
| `productEtaleFactor` | derived from Va3 §6.8.1 local algebra | Generic-stage étaleness localized factorwise. |
| `quadraticUniformizer_eq` | derived from Va3 §6.8.1 local algebra | Aligns the Kummer parameter with the source uniformizer. |

No field of `CanonicalWittLiftGeometry` is supplied directly by GST Theorem 1.6.1, Theorem 1.6.3(a), or purity; those belong outside this local geometry bundle. Theorem 1.6.1 and 1.6.3(a) now appear as the separate fields `ordinaryLocusDense`, `canonicalLift_exists`, and `canonicalLift_hasCM`. Purity remains `ZariskiNagataPurityConsequence` at the finite-level endpoint.

## 5. Lean chain now represented

1. `GSTTorusLiftData` → `torusSpecialPoint_lifts_over_BF` formalizes GST Lemma 8.2.1 relative to reciprocity/class field theory.
2. `GSTCanonicalLiftDensityData` separates ordinary density, canonical-lift existence, CM, torus lifting, and normalization extension.
3. `gst82_ordinary_subset_wittReductions` follows the exact GST pointwise direction.
4. `GSTCanonicalLiftReductionsDense.of_GST82` derives density rather than assuming a `density` field.
5. `gst_preabelian_finiteLevel_from_GST82` passes that theorem to `gst_preabelian_finiteLevel_sourceDerived`, obtaining `Verified.IsFiniteEtaleAlgebra A B` from the actual finite Galois/two-group tower, local branch data, generic étaleness, and purity.
6. `GSTProEtaleSystemData` and `gst_corollary_8_2_3` separately assemble the inverse system, pro-étaleness, smooth finite-type quotients, and extension property.
7. `GST824IntermediateDatum` and `gst_section_8_2_4_residual_DnH` isolate the intermediate-datum input and conclude only the stated `D_n^H`, `n≥4`, characteristic `≥5` application.

## 6. Final verdict

**A. Is the mathematical supplier theorem present in Vasiu's later work?** Yes. GST Proposition 8.2.2 is the density supplier; Corollary 8.2.3 and §8.2.4 apply it.

**B. Is its logical dependency chain explicit?** Yes: Theorem 1.6.1 ordinary density/canonical lifts → Theorem 1.6.3(a) CM → Mumford–Tate torus pullback → Lemma 8.2.1 reciprocity lift → normalization extension → density → Va3 6.8.1 local exclusion → purity → pro-étale model.

**C. How much is represented in Lean?** The supplier's logical assembly, its connection to the substantial verified finite-level Va3 kernel, the pro-system assembly, and the narrow residual application are represented. Deep Shimura-geometric and standard external premises remain explicit parameters.

**D. Remaining standard external theorems:** torus reciprocity/class field theory; Zariski–Nagata purity; standard henselian decomposition/triviality where still packaged; inverse-limit/pro-étale and regularity ascent facts.

**E. Remaining Vasiu/Shimura-geometric inputs:** GST Theorem 1.6.1 ordinary density and canonical-lift existence; GST Theorem 1.6.3(a) CM; construction/pullback of Mumford–Tate tori and adelic component facts; normalization extension; component transitivity and quotient existence; extension-property descent; existence and transfer properties of the intermediate datum.

**F. Circularity?** None found. Density is proved from ordinary density plus pointwise lifting and is then consumed by the finite-level theorem. Finite étaleness is not a supplier field. The pro-system conclusion is downstream of finite transitions.

**G. False intermediate assertion?** None found in the new chain. In particular, the formalization avoids the false/overstrong shortcut “every canonical lift already lies on the upper normalization” and avoids identifying one finite étale level with the full pro-étale tower.

**Verdict: Source closure achieved relative to named external theorems.** This means source closure of the requested Va3 §6.8/GST §8.2 chain, not that class field theory, purity, CM, or all Shimura geometry has been proved internally.
