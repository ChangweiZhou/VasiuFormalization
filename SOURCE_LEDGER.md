> **Ledger status (2026-11-20):** this root ledger is authoritative for new entries; [`docs/SOURCE_LEDGER.md`](docs/SOURCE_LEDGER.md) is an older ledger (last updated 2026-09-05) kept for its historical entries.

# Source ledger — full-object / finite-level separation round (2026-09-19, third)

Direct source `Va3_src/Va3_2003.tex` audited again for §3.2.3 and the proof of
Lemma 6.2.3.  Sentences used, and where they now live:

- **3.2.3 1)** faithfully flat + continuous `G(𝔸_f^p)`-action + equivariant
  generic identification → `FullPrimeToPICM.model_flat`, `model_surjective`,
  `action`, and the clause `genericIso_over` of the new predicate
  `ICMGeometry.IsFullPrimeToPCanonicalModel`.
- **3.2.3 2)** smooth schemes of finite type, finite étale transitions,
  pro-étale cover of `𝓜/H₀` → `IsSmoothLevelTower`, `isProEtaleAtBaseLevel`,
  and the derived theorems `FullPrimeToPICM.finiteLevelGeometry`,
  `level_isHealthyRegular`.  *Not* attached to `𝓜`.
- **3.2.3 3)** EP → `model_extensionProperty` (theorem), consumed as the clause
  `extensionProperty`.
- **3.2.3 6)** "smooth integral model + EP" → the separation itself: Mathlib
  `Smooth` of `𝓜` is *not* this clause; `baseModel_isICM_iff_isFullICM_and_smooth`
  measures the difference exactly.
- **3.2.2 1), 3.2.17** (Faltings) smooth ⟹ healthy regular →
  `level_isHealthyRegular`, and the observation that the action-extension
  argument only needs healthy regularity
  (`extendGenericActionOfHealthyRegular`).
- **6.2.3 (proof)** "`𝒞_p` regular formally smooth with the EP … pro-étale cover
  of the **smooth quasi-compact** `𝒞_p/ℋ₀`" → the verdict that
  `deckQuotientDerived_smooth` and the strict-henselization local noetherianity
  belong to the compact-open quotient, not to the full object.

---

> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Source ledger — iteration 16 update

Direct source `GST_src/ST.tex` audited for the completed local base (see
`GST_LOCAL_BASE_AUDIT.md` §6): `W(k)[[x_1,…,x_{d(r-d)}]]` with `k = \overline{k}`
(ST.tex lines ≈376, ≈444), complete local ring (≈346), canonical Witt lifts
(≈364/≈366), solvable Galois tower over finite DVR extensions of `W(k)` (≈372).

Targets formalized this iteration:
- **Selection of a local factor by a map to a local ring** (new-prompt §3) —
  `existsUnique_proj_of_map_to_local`, `existsUnique_factor_of_map_to_local`
  (`Conditional/HenselianFactorSelection.lean`).
- **Factor projections/idempotents** — `factorProjection`, `factorIdempotent`
  and the idempotent/orthogonality/sum-to-one lemmas.
- **Functoriality under automorphisms** (new-prompt §4) —
  `HenselianFactorFunctoriality`, `factorIndexAction` (packaged per §28).
- **Completed strictly henselian local base** (new-prompt §5) —
  `GSTCompletedLocalBaseData` (`Conditional/CompletedLocalBase.lean`).
- **Completed adjacent base change** (new-prompt §7) — `CompletedBaseChange`,
  `completedBaseChange_moduleFinite`, `completedBaseChangeSection`.
- **Henselian interface correction** (new-prompt §2) —
  `HenselianFiniteAlgebraDecomposition` now requires `[HenselianLocalRing R]`.

Still open (downstream, require the geometric completion instance): §8–§27.

---

# Source ledger — iteration 10 update

Targets touched this iteration (Va2 Lemma 6.8.1 / GST Cor. 8.2.3, quadratic
stage), all in `Verified/SectionedQuadraticNormalization.lean` unless noted:

- **Denominator clearing** `z = a/b = ab·(1/b)²` — `fractionRing_squareRepresentative`.
- **Actual generic quadratic extension** `Frac(E) = Frac(R)(√z)` —
  `QuadraticGenericFiberData` (+ induced `Frac(R) → Frac(E)` algebra).
- **Fraction-field square-class dichotomy** `z ∼ u` or `z ∼ πu` —
  `fractionField_quadratic_squareclass_normalForm`.
- **Adjusted root** `t = √z / s`, `t² = πu`, pulled into `E` by normality —
  `exists_adjustedRoot`, `adjustedRoot_mem_normalization`.
- **Section rules out the vertical class** (derived from `E → V`, no `b ∈ V`
  supplied) — `section_rules_out_vertical_squareclass`; main target
  `sectioned_quadratic_squareclass_is_unramified`.
- **Invariant-ring data corrected** with `algebraMap_injective`
  (`Verified/GaloisPropagation.lean`).
- **Étale identification** `E ≃ R[T]/(T²-u)` remains **Open**
  (`Open/SectionedQuadraticTargets.lean`).

---

# Source ledger — iteration 9 update

Targets touched this iteration:
- **Va2 Lemma 6.8.1 / GST Cor. 8.2.3, quadratic stage.** The square-class/UFD
  reduction (`R[1/π]` a UFD ⟹ horizontal valuations even ⟹ `z = u` or `z = πu`
  up to squares) is now the **proved** `quadratic_squareclass_normalForm`; the
  section elimination of the `z = πu` branch is the **proved**
  `sectioned_second_case_contradiction`. The Kummer normal form is derived, not
  assumed. The full "sectioned quadratic cover ⟹ étale" conclusion remains a
  stated interface (`SectionedQuadraticNormalizationEtale`), pending Stage C.
- **Invariant-ring orbit theorem** (classical): formalized via Mathlib's
  `Algebra.IsInvariant.exists_smul_of_under_eq`, giving `primes_transitive_of_fixedRing`.
- **Finite 2-group subnormal series** (GST pro-2 input): the index-two subnormal
  series `G = G₀ ▷ ⋯ ▷ Gₙ = 1` is the **proved**
  `finite_twoGroup_has_indexTwo_subnormalSeries`.

Not present as supplied source / still out of scope: the density (Prop. 8.2.2),
Zariski–Nagata purity, and the deformation/Hodge machinery, as recorded below.

---

# Source ledger

This ledger records the exact source statements that the formalization targets,
following Sections 1, 6, 12 and 16 of the iteration protocol.  It is the
authoritative place for source citations; `LEDGER.md` (retained) is the more
detailed line-by-line ledger for the global ordinary-locus chain, and
`GST_8_2_AUDIT.md` is the sentence-by-sentence audit of `GST` §§8.2.2–8.2.4.

## 0. Availability of the sources (corrected)

The archives supplied to this repository are:

* `arXiv-math0307098v1.gz` — Vasiu, *Integral canonical models of Shimura
  varieties of preabelian type* (cited `[Va3]`, referred to as `Va2_2003.tex`).
* `arXiv-0811.2970v2.gz` — Vasiu, *Three methods to prove the existence of
  integral canonical models of Shimura varieties of Hodge type*.
* `arXiv-math0208216v4.gz` — **this is the `GST` source**: A. Vasiu,
  *Generalized Serre–Tate Ordinary Theory* (`arXiv:math/0208216v4`).
* `Vasiu_integral_models_streamlined.tex` — the streamlined reconstruction.

**Correction (protocol Section 1).**  The previous ledger stated that `GST` was
"named but not physically present".  **This was an error.**  `GST` **is
present**: it is `arXiv-math0208216v4.gz`.  It has been decompressed to
`GST_src/ST.tex` (a single plain-TeX file, 3525 lines), and the results required
by the protocol have been transcribed below and audited in `GST_8_2_AUDIT.md`.
Every prior occurrence of `GST — not supplied` / `[monograph — not supplied]` has
been corrected in `SOURCE_LEDGER.md`, `LEDGER.md`, and `MOONEN_AUDIT.md`.

Ben Moonen's exposition `[Mo]` is discussed inside `GST` §8.2.5 (a critique of
its Propositions 3.10/3.18/3.22 and Corollary 3.23) but is not itself a supplied
file.  Deligne's characteristic-zero canonical-model theory `[De2]` is likewise
cited but outside the repository.

## 1. Transcribed `GST` results (`GST_src/ST.tex`)

All line numbers refer to `GST_src/ST.tex`; §8.2 is page 151 of the manuscript
(table of contents, ST.tex line 299).

| Result | ST.tex lines | Statement (verbatim shape) |
|--------|--------------|-----------------------------|
| **Theorem 1.6.1** | 752–770 | There is an open, Zariski dense, `G_ℚ(𝔸_f^{(p)})`-invariant subscheme `𝓞 ⊆ 𝒩_{k(v)}` (the *Sh-ordinary locus*) characterized by four equivalent conditions ((a) Sh-ordinary Shimura `F`-crystal; (b) Newton polygon `= 𝔑₀`; (c) a Lie isomorphism of `FSHW` maps; (d) Newton polygon of `(Lie(G̃^ad),φ)`); plus a fifth (e) when `𝕀₀ ≤ 2`.  The **Zariski density** clause is the input to Prop. 8.2.2. |
| **Theorem 1.6.3(a)** | 774–777 | If `k = 𝔽` and `z ∈ 𝒩(W(k))` gives a U-canonical lift, then `A = z*(𝓐)` **has complex multiplication**.  Input to Prop. 8.2.2 (forces the Mumford–Tate group `T₃` to be a torus). |
| **Lemma 8.2.1** | 2877–2881 | For a map `s₂:(T₂,{h₂})→(T₃,{h₃})` of `0`-dimensional Shimura pairs with `T₂ ↠ T₃`, `Ker(s₂)=T₁`, and a compact open `T_{2,p} ⊇ T_{1,p}`, the map `s_{2,p}(B(𝔽))` on `B(𝔽)`-points is **onto**.  (Proof uses `T₁(ℚ_p)=T₁(ℚ)T_{1,p}`, the reciprocity map, class field theory, and that `B(𝔽)` has no unramified finite extensions.) |
| **Proposition 8.2.2** | 2883–2885 | The image `Im(𝒩₁(W(𝔽)) → 𝒩(𝔽))` is **Zariski dense** in `𝒩_{k(v)}`. |
| **Corollary 8.2.3** | 2887–2891 | Under `p ≥ 3` and `o := |Z(G^sc)|` a power of `2`, the `O_{(v)}`-scheme `𝒩₁` with its `G_{1,ℚ}(𝔸_f^{(p)})`-action is an **integral canonical model** of `(G_{1,ℚ},X₁,H_{1,p},v)`.  (Proof: `𝒩₁ → 𝒩` is pro-étale above the dense set of Prop. 8.2.2; classical purity `[Gr2, Exp. X, Thm. 3.4(i)]` promotes this to pro-étale everywhere; `𝒩` regular formally smooth ⇒ `𝒩₁` regular formally smooth; then finite-level étale quotients give smoothness, finite type, and the extension property.) |
| **§8.2.4** | 2893–2897 | Applications to `[Va3]`: for `(G_{2,ℚ},X₂)→(G_ℚ,X)` with `G_{2,ℚ}^der → G_ℚ^der` an isogeny, `G_{2,ℚ_p}` unramified and a hyperspecial `H_{2p} ↦ H_p`, the normalization of `𝒩_{O_{(v₂)}}` in `Sh(G_{2,ℚ},X₂)/H_{2p}` is (i) a pro-étale cover of an open-closed subscheme of `𝒩_{O_{(v₂)}}` and (ii) an integral canonical model of `(G_{2,ℚ},X₂,H_{2p},v₂)`.  This proves `[Va3, Thm. 6.1.2*]` for adjoint types `A_{2ⁿ-1}, B_n, C_n, D_n^ℝ, D_n^ℍ`, completing (last step) the existence of integral canonical models for `D_n^ℍ` (`n ≥ 4`) at primes `≥ 5`. |
| §8.2 preamble | 2865–2876 | The setup: `(f,L,v)` a standard Hodge situation, a map `(G_{1,ℚ},X₁)→(G_ℚ,X)` with (i) equal reflex fields, (ii) `G_{1,ℚ_p}` unramified, (iii) epimorphism with kernel a torus `T₁` with `H¹(E,T_{1,E})=0`; `𝒩₁` = normalization of `𝒩` in `Sh(G_{1,ℚ},X₁)/H_{1,p}`. |
| §8.2.5 Remark | 2899 | Critique of `[Mo]`: handling `[Va3, Thm. 6.1.2*]` "only at the level of DVRs is pointless"; `[Mo, Prop. 3.22]`, the descent of `[Mo, Prop. 3.10]`, and hence `[Mo, Prop. 3.18, Cor. 3.23]` are declared incorrect. |

### Results cited inside the proofs of Prop. 8.2.2 and Cor. 8.2.3

| Cited item | Where | Role |
|------------|-------|------|
| Theorem 1.6.1 (Zariski density) | 8.2.2 | every Sh-canonical lift lies in `Im(𝒩₁(W(𝔽))→𝒩(W(𝔽)))`; density of `𝓞`. |
| Theorem 1.6.3(a) | 8.2.2 | `z*(𝓐)_ℂ` has CM ⇒ `T₃` is a torus. |
| Lemma 8.2.1 | 8.2.2 | lifts `z_{E(G,X)}` to a `B(𝔽)`-point of `Sh(T₃,{h₃})/T_{3,p}`, hence of `𝒩₁`. |
| `[Va3, Lem. 3.1.3]` | 8.2.2 | `T_{1,ℚ_p}` unramified ⇒ `T_{1,ℚ}` extends to a torus over `ℤ_{(p)}`. |
| `[De2, Cor. 5.4]` | 8.2, 8.2.1 | functoriality of the Shimura tower. |
| `[Mi1, Lem. 4.12/4.13]`, `[Mi1, §1]` | 8.2, 8.2.3 | `X ≅ X₁`; surjectivity/reciprocity of connected components. |
| `[Mi2, Lem. 4.10]`, `[Lan, Ch. XI §4 Thm. 4]` | 8.2.1 | `T₁(ℚ_p)=T₁(ℚ)T_{1,p}`; class field theory. |
| `[Va3, Rm. 6.2.3.1]`, `[Va3, Lem. 3.3.2]` | 8.2.3 | `2^m`-torsion pro-finite Galois covers; transitive component action. |
| **`[Va3, proof of Lem. 6.8.1]`** | 8.2.3 | *no finite `W(𝔽)`-monomorphism `W(𝔽)[[x₁,…,x_d]] ↪ E₁` becomes, after inverting `p`, an étale cover of degree `2`* — the **local Kummer / ramification obstruction** (this is the slice verified in `RequestProject.Verified`). |
| **`[Gr2, Exp. X, Thm. 3.4(i)]`** | 8.2.3 | **purity of the branch locus** — see Section 2 below. |
| `[Va3, proof of Prop. 3.4.1]` | 8.2.3 | existence of a finite-type quotient `𝒩/H^{(p)}`. |
| Definition 1.5.3 | 8.2.3 | `𝒩` is a regular, formally smooth `O_{(v)}`-scheme. |

## 2. The purity theorem used by Vasiu (protocol Section 6)

* **Exact citation** (`GST` §8.2.3, ST.tex line 2889): *"based on the classical
  purity theorem of `[Gr2, Exp. X, Thm. 3.4 (i)]`"*.
* **Source** (`GST` bibliography, ST.tex line 3467): `[Gr2]` = A. Grothendieck et
  al., *Cohomologie locale des faisceaux cohérents et théorèmes de Lefschetz
  locaux et globaux* (Séminaire de Géométrie Algébrique du Bois-Marie 1962,
  **SGA 2**), North-Holland, 1968.  **Exposé X, Théorème 3.4 (i)** is the
  **Zariski–Nagata purity of the branch locus**.
* **Exact statement (Zariski–Nagata, SGA 2 X.3.4(i)).**  Let `X` be a regular
  (equivalently, locally a regular local ring) locally Noetherian scheme and
  `f : Y → X` a finite dominant morphism with `Y` normal that is étale over the
  complement of a closed subset of codimension `≥ 2` (equivalently: unramified in
  codimension one — the branch locus, if nonempty, is **pure of codimension one**).
  Then the branch locus is pure of codimension one; consequently, if `f` is
  unramified in codimension one and `X` is regular, `f` is étale.  In `GST` it is
  applied to conclude: a finite cover that is pro-étale above a dense set of
  `W(𝔽)`-points (local unramifiedness there) and satisfies the codimension-one
  obstruction of `[Va3, Lem. 6.8.1]` is pro-étale **everywhere**.
* **Hypotheses actually needed by Vasiu.**  `𝒩` regular and formally smooth over
  `O_{(v)}` (Definition 1.5.3); `𝒩₁ → 𝒩` finite, generically étale, with `𝒩₁`
  normal (a normalization); pro-étaleness above the Zariski-dense image of
  Prop. 8.2.2; and the degree-`2` ramification obstruction of `[Va3, Lem. 6.8.1]`
  (the local Kummer step).
* **General theorem vs. restricted case.**  Vasiu invokes the **general**
  Zariski–Nagata theorem over the regular scheme `𝒩` (dimension `> 1`), *not* a
  DVR-only case.  Therefore the DVR criterion
  `Verified.dvr_etale_of_finite_torsionFree_formallyUnramified` is **not** a
  theorem-level restriction of it: it is the standard one-dimensional étaleness
  criterion (finite + torsion-free + formally unramified ⇒ finite étale) and does
  not imply, nor is implied by, the higher-dimensional purity statement.  Purity
  is kept as a **structured conditional input**
  (`Verified.AffinePurityInput.branch_prime`), and the genuine Zariski–Nagata
  theorem is recorded as a Mathlib gap.
* **Citation-language correction (protocol Section 15).**  The Lean interface
  `Verified.AffinePurityInput` is **not** the verbatim statement of SGA 2,
  Exposé X, Théorème 3.4 (i).  It should be labelled:

  > *Scheme-theoretic consequence of Zariski–Nagata purity required by Vasiu.*

  The three items requested by protocol Section 15:
  1. **The actual theorem in SGA 2** is the Zariski–Nagata purity of the branch
     locus stated verbatim above (Exposé X, Théorème 3.4 (i)): over a regular
     locally Noetherian `X`, a finite dominant `f : Y → X` with `Y` normal that
     is unramified in codimension one is étale; equivalently the branch locus is
     pure of codimension one.
  2. **Reduction to the finite-cover branch-prime statement.**  Affinely, with
     `X = Spec A`, `Y = Spec B`, `A → B` finite: purity says the non-étale locus
     `V(𝔟) ⊆ Spec B`, if nonempty, is pure of codimension one; taking a
     generic point of a codimension-one component gives a prime `𝔮` with
     `¬ EtaleAtPrime A B 𝔮` whose base contraction `𝔮 ∩ A` has height one.  That
     existence-of-a-height-one-branch-prime conclusion is exactly
     `Verified.AffinePurityInput.branch_prime`.  The *stronger* topological
     conclusion "a whole special-fibre component lies in the branch locus" is
     **derived** (from verticality + the height-one lemma +
     `LiftedEtaleLocusMeetsEveryVerticalComponent`), not packaged into the
     purity hypothesis.
  3. **Additional hypotheses used in the reduction:** `A` a Noetherian regular
     domain (for the codimension/height calculus and the height-one minimality
     lemma); `A → B` finite of finite presentation (for local-to-global
     étaleness); `B` normal (a normalization; torsion-free over `A`); and
     generic étaleness (`GenericallyEtaleAwayUniformizer`, the algebraic form of
     étale after inverting the uniformizer).

* **Proved special cases (purity discharged).**  The interface
  `AffinePurityInput` is now *proved* (no sorry/axioms) in two cases, file
  `RequestProject/Conditional/ZariskiNagataPurityDischarge.lean`:
  (a) `affinePurityInput_of_basis` — `A` Noetherian domain, `B` finite **free**
  over `A`, generically étale away from `π` (discriminant purity,
  `Foundations/FreeDiscriminantPurity.lean`; field case Stacks 0BIL in
  `Foundations/EtaleTraceForm.lean`, adapted from AxiomMath/Stacks, Apache-2.0,
  commit f56a316dd);
  (b) `affinePurityInput_of_normal_dim_two` — Zariski–Nagata in dimension two
  (Stacks 0BMA, `d = 2`): `A` Noetherian local integrally closed domain with
  `𝔪 = (x, y)`, `ht 𝔪 = 2`; `B` finite, integrally closed domain, `A ↪ B`
  (`Foundations/PurityDimensionTwo.lean`: `free_of_normal_over_regular_dim_two`,
  `etale_of_isEtaleAt_punctured_dim_two`).  Consumer corollaries:
  `gst_finiteLevel_of_free`, `gst_preabelian_finiteLevel_of_free`,
  `gst_finiteLevel_of_normal_dim_two`.  Still open: the general-dimension
  theorem (Stacks 0BMB, induction via 0BLM / local Lefschetz), the finite
  *flat* (non-free, non-local) case via localization, normality of regular
  local rings, and non-domain normal `B`.

## 3. Terminology note: Vasiu's "pro-étale" (protocol Section 12)

* **Vasiu's definition** (`GST` §8.2.3–§8.2.4, and `[Va3, Def. 3.2.3]`).  `𝒩₁` is
  a **pro-étale cover** of `𝒩` means: `𝒩₁` is the projective limit of a tower of
  **finite étale** covers `𝒩₁/H₁^{(p)} → 𝒩/H^{(p)}` indexed by shrinking compact
  open subgroups `H₁^{(p)} ⊆ G_{1,ℚ}(𝔸_f^{(p)})`, with **finite étale transition
  maps** `𝒩₁/H₁'^{(p)} → 𝒩₁/H₁^{(p)}`.  This is an **inverse system of finite
  étale schemes**.
* **Modern interpretation.**  This is *not* the Bhatt–Scholze pro-étale topology.
  It is the classical notion "projective limit of a filtered inverse system of
  finite étale covers with affine (finite) transition maps".  The two agree at
  the level of the specific towers Vasiu uses, but the equivalence is **not**
  assumed here.
* **Finite-level objects.**  Each `𝒩₁/H₁^{(p)} → 𝒩/H^{(p)}` is a genuine finite
  étale morphism of `O_{(v)}`-schemes of finite type; this is the object our
  finite-level theorem `Verified.etaleAt_of_dense_etaleLocus` targets.
* **Transition maps.**  Finite étale, so the inverse limit is again pro-(finite
  étale).
* **What must be proved at each finite level.**  That `𝒩₁/H₁^{(p)} → 𝒩/H^{(p)}`
  is finite étale — reduced (via purity + density) to étaleness above a dense set.
* **Passage to the inverse limit.**  `𝒩₁ = lim 𝒩₁/H₁^{(p)}` is pro-étale over
  `𝒩`; this inverse-limit step is recorded as an open globalization target
  (`MATHLIB_GAPS.md`, "finite étale inverse systems").
* **Formalization order.**  Finite-level étaleness first
  (`Verified.BranchLocus`); the inverse-limit statement is left `Open`.

## 4. Verified local source items

| Item | Source | Lean |
|------|--------|------|
| Local Kummer valuation obstruction: `b^ℓ = u·π^a`, `0 ≤ a < ℓ`, tame ⇒ `a = 0`; residual cover finite étale | `Va2_2003.tex` §6.8.1; `GST` §8.2.3 via `[Va3, proof of Lem. 6.8.1]` (ST.tex 2889) | `Verified.local_kummer_going_up`, `Verified.generic_kummer_root_forces_exponent_zero`, `Verified.kummerAlgebra_isEtale_of_exponent_zero` |
| One-dimensional étaleness criterion over a DVR: finite + torsion-free + formally unramified ⇒ finite étale | standard commutative algebra (**not** Zariski–Nagata purity) | `Verified.dvr_etale_of_finite_torsionFree_formallyUnramified` |
| Kummer cover ⇒ formal unramifiedness / finiteness (supporting infra) | `Va2_2003.tex` §6.8.1 | `Verified.kummerAlgebra_formallyUnramified_of_exponent_zero`, `Verified.kummerAlgebra_finite` |

## 5. Verified finite-level geometric items (this iteration)

| Item | Source | Lean |
|------|--------|------|
| Density meets every irreducible component (Noetherian) | `GST` §8.2.3 density input; protocol §10 | `Verified.dense_meets_irreducibleComponent` |
| Branch-locus elimination: dense étale locus + structured purity ⇒ empty branch locus ⇒ finite étale | `GST` Cor. 8.2.3 (ST.tex 2887–2891); protocol §5 | `Verified.branchLocus_eq_empty_of_dense_etaleLocus`, `Verified.etaleAt_of_dense_etaleLocus` |
| Vertical codimension-one lemma: codim-1 irreducible in the special fibre inside a codim-1 component = that component | `GST` §8.2.4 codimension bridge; protocol §9 | `Verified.verticalCodimOne_isXkComponent` |
| Capstone: density + purity + verified Kummer module ⇒ finite Kummer cover étale everywhere | `GST` Cor. 8.2.3; protocol §11 | `Verified.etale_everywhere_of_dense_kummer_lifts` |

## 6. Global chain (conditional / open)

See `LEDGER.md` for the nine-item chain and `GST_8_2_AUDIT.md` for the
sentence-by-sentence dependency audit of §§8.2.2–8.2.4.  The finite-level
density–purity **elimination** step is now `V` (verified); the density supplier
(Prop. 8.2.2), the general purity theorem, the pro-étale inverse limit, and the
smoothness/extension-property descent remain `C`/`O`.

## 7. The intended final theorem (transcription target)

Conceptual form: Shimura datum of preabelian type + unramified hyperspecial prime
`p ≥ 5` ⇒ existence and uniqueness of an integral canonical model.  Faithful
hypotheses to reproduce (from `Va3` and the streamlined reconstruction):
preabelian type; `p ≥ 5`; hyperspecial/unramified at `p`; reflex field / base
`O_{E,(v)}`; level `H_p` at `p` and `H^p` away from `p` with prime-to-`p` Hecke
action; connected vs. full; extension property; faithful flatness, finite type,
normality, smoothness; uniqueness/functoriality.  Lean status: `IsICM` and
`icm_unique` are formalized abstractly (`Framework.lean`); the existence theorem
for preabelian type remains conditional (`Main.preabelian_conditional`) on the
inputs recorded above.

## Conditional completed-local algebra layer (2026-07-15)

Defined in: `Conditional/CompletedInvariantBaseChange.lean`, `Conditional/HenselianFactorTransitivity.lean`, `Conditional/CompletedFactorDichotomy.lean`.
Uses: standard tensor base change, Reynolds averaging, henselian finite-product decomposition/functoriality, local-ring idempotent triviality.
Used by: the pending conditional completed finite-(2)-group theorem.
Removes assumption: fixed rings after tame completed tensor base change; factor transitivity; supplied one/two-factor dichotomy; supplied split-factor triviality.
Source status: Vasiu-specific deductions are proved; normalization/completion comparison remains a standard external input.


## Preferred Witt-density finite-level route (2026-07-22)

The Kummer component surrogate is superseded as the preferred route. The current chain is: Witt reduction density → a Witt point on every special-fibre component → genuine completed tower data → completed selected cover étale → faithful-flat descent → Galois propagation at the reduction point → integral going-up → generalization in the open étale locus → vertical generic branches étale → purity → finite étale finite-level cover. See `RequestProject/Conditional/GSTFiniteLevelFromWittDensity.lean` and `GST_FINITE_LEVEL_FROM_WITT_DENSITY_REPORT.md`. The remaining explicit geometric input constructs `WittLiftToCoverData`; it does not return an étaleness conclusion.


## Frozen source-derived finite-level GST kernel (2026-07-24)

The preferred finite-level boundary is now `gst_preabelian_finiteLevel_sourceDerived`.
`CanonicalWittLiftGeometry.toWittLiftToCoverData` constructs the canonical adapter
internally from primitive lift geometry, the global `TwoGroupTower`, and
`D.toFiniteGroupQuotientData`; oddness over `A` is derived from `IsUnit (2 : V)`.
The raw completed tower and terminal raw comparison are therefore no longer
caller-supplied.  The old arbitrary-adapter theorem remains only as historical
compatibility.  See `MINIMAL_GST_KERNEL_FINAL_AUDIT.md` for the classified
dependency boundary.

## Va3 §6.8 and GST §8.2 supplier closure (2026-07-30)

| Source result | Exact role | Lean representation | Status |
|---|---|---|---|
| Corrected preabelian paper, arXiv:math/0307098v1, Lemma 6.8.1 | Componentwise Witt lifts plus the sectioned quadratic/Kummer exclusion imply local/pro-étaleness | completed-local and finite-level chain ending in `gst_preabelian_finiteLevel_sourceDerived` | verified in substantial finite-level detail; pro passage conditional |
| Same, Criteria 6.8.2(b) | Dense reductions of special points meet every special-fibre component | `wittLift_meets_minimalPrimeComponent` | Verified |
| GST, arXiv:math/0208216v4, Lemma 8.2.1 | Lift torus special points over `B(F)` by reciprocity and class field theory | `GSTTorusLiftData`, `torusSpecialPoint_lifts_over_BF` | assembly Verified; arithmetic input external |
| GST Theorem 1.6.1 | Dense ordinary locus and canonical lifts | fields of `GSTCanonicalLiftDensityData` | Source-specific-open |
| GST Theorem 1.6.3(a) | Canonical lift has CM | `canonicalLift_hasCM` | Source-specific-open |
| GST Proposition 8.2.2 | Upper Witt reductions are dense | `GSTCanonicalLiftReductionsDense.of_GST82` | logical assembly Verified |
| GST Corollary 8.2.3 | Pro-étale normalization, smooth finite quotients, extension property, integral model | `GSTProEtaleSystemData`, `gst_corollary_8_2_3` | logical assembly Verified relative to named inputs |
| GST §8.2.4 | Complete residual `D_n^H`, `n≥4`, characteristic `≥5` | `GST824IntermediateDatum`, `gst_section_8_2_4_residual_DnH` | logical assembly Verified relative to intermediate/transfer input |
| SGA 2 `[Gr2, Exp. X, Thm. 3.4(i)]` | Zariski–Nagata purity | `ZariskiNagataPurityConsequence` | Conditional-standard (proved for free `B` and for `dim A = 2` local: `Conditional/ZariskiNagataPurityDischarge.lean`) |

Historical correction: the corrected 2003 paper leaves final noncompact cases to later work; GST §8.2 explicitly supplies and applies criterion (b). Bibliography labels are not stable, so the ledger identifies works by title/arXiv/section. The toroidal source is not needed for the GST criterion-(b) residual completion.

## Frozen minimal verification core (2026-07-31)

`RequestProject.MinimalCore` is the public entry point for the three separate
kernels classified in `MINIMAL_CORE_BOUNDARY.md`: completed-local going-up (and
the explicitly conditional finite-level corollary), forward degree-four tensor
invariance conditional on `EndLieTraceKillingData`, and the ring-general
truncated-exponential law conditional on factorial units and `X^p = 0`.
`Open.GSTCanonicalLiftReductionsDense` remains a source-specific density input
to the finite-level theorem.  No conjunction of these kernels, full Lie
recovery, reductivity, or global preabelian conclusion is claimed.

## Actual Killing form and forward target-Lie invariance (2026-07-30)

The §3.2 / Proposition `prop:lie-recovery` degree-four minimal core is now
formalized in `Verified/EndomorphismTraceAdjointInvariance.lean`,
`Verified/ActualKillingForm.lean`, `Conditional/EndLieTraceKillingData.lean`,
and `Conditional/DerivedAdmissibleTensorInvariance.lean`.  The Killing form is
the canonical `Tr(ad_x ad_y)` form.  Its invariance, trace-orthogonal stability,
and invariance of `π₀`, `B`, and `B*` are proved, yielding only the source's
forward target-Lie inclusion in the family stabilizer.  No reverse inclusion,
exact generic-locus recovery, or reductivity follows here.

Remaining source input: perfect restricted trace and perfect/integral actual
Killing form at good primes; deriving root-`sl₂` nilpotence from the dimension
bound; choosing integral Chevalley root spaces; integral torus weight
reconstruction; generation of the semisimple group; smooth reductivity and
schematic-closure equality; and any reverse stabilizer inclusion required by
the separate locus family.  The formerly opaque “integral truncated
exponentials” step is now replaced by the verified implication `X^p = 0` ⇒ an
integral additive one-parameter family `t ↦ exp_<p(tX)`, in
`Conditional/RootVectorTruncatedExponential.lean`.

## Integral degree-four tensor invariance

The forward tensor-invariance part of Proposition `prop:lie-recovery` and
Definition `def:admissible-tensors` is represented by the preferred
`targetLie_le_degreeFourTensorStabilizer_of_perfectForms` over an arbitrary
commutative ring.  The former source-context wrapper
`integral_targetLie_le_degreeFourTensorStabilizerLie` is deprecated because its
faithful-flatness, reducedness, and DVR hypotheses are extraneous.  Given finite freeness
and perfectness of the canonical restricted trace and actual Killing forms,
the target Lie algebra fixes `π₀`, `B`, `B*`, and their actual degree-four mixed
tensors.  Perfectness at allowed primes, deriving root-`sl₂` nilpotence, integral
Chevalley root-space and torus-weight choices, root/torus reconstruction,
smooth reductivity, and schematic-closure equality remain open.  Conditional
on `X^p = 0`, the integral truncated exponential, scalar additive law,
invertibility, and inverse `exp_<p(-tX)` are verified.

## Root-string nilpotence kernel for Proposition 4.3.10(b)

`RequestProject.Verified.RootStringNilpotence` formalizes the concrete bounded
filtration consequence of the root-`sl₂` paragraph: a chosen endomorphism that
strictly advances an exhaustive filtration ending at zero satisfies `X ^ p =
0`.  `RequestProject.Conditional.RootSl2ToTruncatedExponential` derives
`RootVectorNilpotenceData` from this result and exports the zero, additive,
unit, and inverse laws for the integral truncated exponential.

## Generic root-`sl₂` bound and integral lattice descent

`RequestProject.Conditional.RootSl2GenericFiberNilpotence` now represents the
actual characteristic-zero decomposition data: an `sl₂` triple, finitely many
invariant irreducible summands, their dimensions, and an intertwining direct
product equivalence. The only external representation-theoretic input is the
precise one-summand theorem `IrreducibleRootSl2Nilpotence`; it does not state
global or integral nilpotence. Summandwise nilpotence is assembled globally.

`RequestProject.Verified.EndomorphismNilpotenceDescent` proves power/base-change
compatibility and descent under injectivity, faithfully flat extension, and
fraction-field extension of a torsion-free lattice.
`RootVectorNilpotenceData.of_rootSl2DimensionBound` combines these pieces and
derives integral `X ^ p = 0`; it does not ask for a filtration or nilpotence.

Construction of the integral Chevalley root vector and the concrete generic
decomposition from the group scheme, and promotion to an affine root subgroup
scheme, remain open. The tensor concern and Proposition 4.3.10(b) are not
resolved.

## Vasiu Lemma 3.1.6: derived group plus connected centre

`RequestProject.Verified.SplitTorusCharacterKernel` proves that a full-rank
map of finite free integral character lattices has finite cokernel.
`RequestProject.Conditional.DerivedCentreReductivity` assembles the source
argument from exact interfaces for the diagonalizable kernel, central
quotient, quotient reductivity, proper/fibrewise-closed canonical map, and
schematic-closure minimality.  The separate public entry point is
`RequestProject.MoonenDerivedCentreCore`.  Detailed source status is in
`DERIVED_CENTRE_REDUCTIVITY_SOURCE_AUDIT.md`.

## Proposition `prop:lie-recovery`, §3.2 — root one-parameter sentence

- `Verified/RootMatrixOneParameter.lean`: verified matrix exponential laws, natural functor-of-points family, primitive coordinate recovery, extension-algebra injectivity, and explicit coordinate-ring surjectivity.
- `Conditional/RootSl2ClosedOneParameter.lean`: derives matrix nilpotence from the existing root-`sl₂` dimension-bound constructor and applies the closed-family result after a basis and primitive coordinate are supplied.
- Boundary: the scheme-theoretic open-factorization theorem is a precise standard interface; actual Chevalley coordinate construction and subgroup identification remain open.

## Separated integral weights and corrected AE.3 root-family boundary

- Verified: unit-separated finite weights plus annihilation by the split
  polynomial give integral orthogonal projectors, a complete direct-sum
  decomposition, and scalar action on every summand.
- Source-specific: Vasiu's actual integral Cartan operator and bounded
  root-`sl₂` weights must supply separation and the split annihilating relation.
- Root family: the explicit pullback represents the actual natural family,
  is surjective under primitive-coordinate data, and the family universally
  has unit determinant.  The remaining affine/open scheme facts are exact
  interfaces indexed by this data, following the corrected AE.3 architecture.

## Addenda and Errata §AE.3 — elementary torus reconstruction

- `Verified/OneDimensionalTorusCharacters.lean`: integer characters,
  differential scalars, residue-characteristic injectivity, and local unit
  criterion.
- `Conditional/ElementaryPLieRecoverable.lean`: generic character eigenbasis
  to integral split-spectrum annihilation, decomposition, scalar action, and
  recovery of occurring characters.
- `MoonenPLieRecoverableTorusCore.lean`: independent public entry point.
- `P_LIE_RECOVERABLE_TORUS_SOURCE_AUDIT.md`: exact logical/source boundary.
- Remaining: finite generated-family refinement, actual standard subtori, and
  the standard faithful split-torus reconstruction theorem.

## AE.3 root-string primitive coordinate (Prompt 2 partial)

`Verified/RootStringPrimitiveCoordinate.lean` proves that explicit adjacent
integral root-string action formulas yield a unit root entry, zero identity
entry, and vanishing higher powers in the selected coordinate, and constructs
`RootCoordinateData.of_rootStringBasis`.  Bounded-degree additive-family
uniqueness, Chevalley root-subgroup identification, and SGA 3 generation remain
open.

## AE.3 finite generating-family torus reconstruction (2026-08-01)

- `Verified/CommutingPolynomialProjectors.lean`: commuting Lie operators give commuting polynomial evaluations.
- `Verified/FiniteOrthogonalIdempotents.lean`: reusable finite orthogonal-idempotent range decomposition.
- `Conditional/PLieRecoverableTorus.lean`: source-facing common character data; derived generator data, joint projectors, partition of unity, joint decomposition, scalar action, full-character recovery, and exact represented-torus reconstruction boundary.
- `MoonenPLieRecoverableTorusCore.lean`: public elementary and finite-family entry point.

### AE.3 split-torus endpoint repair
The final represented-torus interface now uses the canonical recovered common
integral decomposition and the actual action character on every joint spectral
summand.  Character equality is derived generatorwise from Lie differentials;
faithful represented-torus equality remains relative only to the standard
split-torus reconstruction theorem.  No construction of Vasiu's actual
standard subtori or numerical-bound verification is claimed.

### Corrected AE.3 bounded-degree root-family uniqueness
Polynomial representations and the universal bivariate group-law formulation
are verified in `RequestProject/Verified/BoundedAdditiveMatrixFamily.lean` and
exported by `RequestProject/MoonenBoundedRootFamilyCore.lean`.  The complete coefficient chain, derived nilpotence, bounded uniqueness, and
arbitrary-extension-parameter natural-family identification are verified.
Constructing the actual represented Chevalley polynomial family remains open.

### Represented Lie-action semantic repair (2026-08-02)
The final interface is now `RepresentedSplitTorusLieAction`: each represented torus has actual generator endomorphisms, and its action character is tied to those operators by their action on the common generic basis.  Theorems `actionCharacter_eq_of_lieAction_eq_H` and `recoveredActionCharacter_eq_of_lieAction_eq` recover character functions from equality of these actual operators; `pLieRecoverable_tori_equal_of_lie_equal` then gives equality of faithful represented split tori relative only to the standard faithful-character reconstruction field.  The recovered joint decomposition is unchanged.  Construction of Vasiu's standard subtori, numerical bounds, the range `s ≤ p ≤ 2s`, root-subgroup reconstruction, and SGA 3 assembly remain open.

## Corrected AE.3 bounded-family stage
`RequestProject.Verified.BoundedAdditiveMatrixFamily` now verifies the full algebraic implication from the universal degree-`<p` additive law, identity, differential, and factorial units to the canonical truncated exponential and uniqueness.  Actual Chevalley-family construction remains source-facing input.

## Polynomially represented root-family adapter (2026-08-02)
- `Conditional/PolynomiallyRepresentedRootFamily.lean`: actual natural family
  plus coordinate polynomials; derives the bounded family, universal law,
  identity, differential, and canonical truncated-exponential identification.
- `MoonenChevalleyRootFamilyCore.lean`: public adapter entry point.
- Exact remaining source input: the represented Chevalley root-family matrix
  coefficients are the standard integral root-string polynomials, their degree
  is bounded by maximal root-string length `< p`, and their coefficient of
  `t` is the integral root vector.

## AE.3 integral Chevalley root strings (2026-08-02)
- `Conditional/IntegralChevalleyRootStrings.lean`: finite based strings and the
  exact divided-power formula interface for the actual normalized root family;
  derived coordinate polynomials, degree `<p`, root-vector linear coefficient,
  bounded family, canonical exponential equality, primitive coordinate, and
  closed immersion.
- `MoonenChevalleyRootStringCore.lean`: public entry point.
- `CHEVALLEY_ROOT_STRING_POLYNOMIAL_SOURCE_AUDIT.md`: exact formula and source
  boundary.
- Exact standard input: instantiate the formula and a unit terminal adjacent
  coefficient for each integral Chevalley representation in Vasiu.
- Open: source-wide instantiation, numerical torus ranges, equality of both
  groups' root families, and SGA 3 big-cell recovery.

## AE.3 numerical ranges (partial, 2026-08-02)
`Conditional/StandardSl2RepresentationBound.lean` internalizes the finite
maximum defining `s(H',M)`, the root-string degree arithmetic, and easy-range
nondivisibility.  Source-specific construction of standard coroot subtori remains open.  The
mixed-range rank-one root-`sl₂` position mechanism is verified from actual
`E,F` kernels; the remaining exact input is multi-root descent/direct-sum for
the explicitly defined signature intersections.
- `Conditional/AE3EasyRangeTorusRecovery.lean`: derives easy-range
  `PLieRecoverableTorusData` and faithful torus recovery from supplied actual
  standard-subtorus data; nondivisibility is not a field.

## Corrected AE.3 fourth step (2026-08-02)
`Conditional/AE3NormalizedRootRecovery.lean` verifies actual normalized root
family and root subgroup functor equality from the integral Chevalley formulas
and common Lie root matrices.  `Conditional/SGA3RootBigCell.lean` is the exact
standard SGA 3 endpoint.  Source-wide instantiation and nilpotent alignment
remain open.

## AE.3 timeout rescue ledger (2026-08-02)
- Verified: rank-one positions; positions in a supplied labelled finite string
  decomposition; easy `p>2s` implication; normalized root families from common
  root matrices; square-zero unit linearization; projector image/kernel split.
- Conditional exact boundaries: actual integral labelled-string descent;
  mixed-range full-character action; SGA 3 same dense open image; projector
  kernel triviality modulo the next layer; smooth Lie-to-group realization.
- Open: mixed-range represented torus equality, reduced-overlap group equality,
  nilpotent induction, `AUT^ss`, amalgamated sums, and global closure.
The former SGA 3 and reduced-overlap files are quarantined under `Scratch`.

## Corrected AE.3 completion cone (2026-08-03)
- `AE3AUTssSpecialFibre`: actual projector-defined `AUT^{ss}` maps, central-isogeny boundary, maximal-torus transfer, numerical recovery, normalized-root big cells, and geometric-fibre-to-reduced equality.
- `AE3TorusLieCongruence`: concrete `TorusLieCongruentMod`, first-order unit conjugation, derived Lie/kernel intersection argument, smooth Lie-element lift boundary, actual torus transition, and finite nilpotent induction.
- `AffineAmalgamatedGroup`: explicit compatible-family coordinate algebra and an exact affine-group descent/effectivity interface indexed by that algebra, local groups, overlap maps, and cocycle; smoothness/reductivity and closure-density remain named standard inputs.
- `AE3GlobalReductiveClosure` and `MoonenClaim592Core`: concrete corrected three-case closure proposition; Claim 5.9.2 is reduced to the exact standard and source-specific interfaces listed in `MOONEN_CLAIM_592_FINAL_DEPENDENCY_AUDIT.md`.


## Good-Hodge product status (2026-08-03)

The product reduction represented by an exact source-indexed quasi-product/Segre interface; the final output is assembled in Lean.  This is not classified as a fully internal proof of Vasiu §6.5.1.


## Classical cover and residual target repair (2026-08-03)

The simple classical cover constructors now assemble actual candidate groups,
group homomorphisms, integral alternating forms, submodule lattices and PEL
centralizers, relative to explicitly indexed standard property theorems; no
interface outputs the final cover.  The quasi-product group/datum and
Deligne/reflex/integral portions remain exact source interfaces, while the
linear product form, lattice and Segre map are constructed internally.  The
preabelian source and target normalizations are distinct, and the residual
`D_n^H` transfer is load-bearing for the final target integral canonical model.

## Fixed-semantic Claim 5.9.5 and residual transfer (2026-08-03)

The good-cover endpoint now depends on `HodgeCoverTheory`, constructed
Dynkin-indexed candidates, and separately named candidate-indexed property
theorems.  Product lattice and embedding goodness use fixed closure theorems.
The nontrivial `A_l` central-extension field consumes the finite-kernel,
surjectivity, PEL-reductivity, and no-doubling inputs.  The final residual
passage uses four exact GST target interfaces; it is a source reduction rather
than an internal proof of target geometry.


## Final type-faithfulness audit (2026-08-03)

The Claim 5.9.5 cone now uses group-valued adjoint and derived operations.
Adjoint identifications are group isomorphisms; derived isogenies are group
homomorphisms satisfying the fixed `IsIsogeny` predicate; and reflex-field
compatibility is equality in one fixed reflex-field-object type.  The corrected
PEL carrier is definitionally the original carrier.  The nontrivial `A_l`
central-extension theorem has no arbitrary map: it applies to
`aNontrivialCentralMap` and requires its actual two-torus/PEL diagram.

Final classifications:
- Problem 5.9.4: **conditional proof relative to named SGA 3
  quotient/properness/closure theorems**.
- Claim 5.9.2: **proved for the formalized corrected AE.3 source package,
  relative to named standard interfaces**.
- Claim 5.9.5: **proved for the formalized nonempty finite-product classical adjoint
  package, relative to named Deligne, PEL, reflex-field, integral-model,
  central-extension, and iterated quasi-product interfaces**.
- Residual preabelian passage: **assembled from the general finite-product classical good Hodge
  cover and four typed GST target interfaces; target geometry remains an exact
  source boundary**.


## Public AE.3 schematic-closure migration and post-migration rescue (2026-08-10)

- `AffineAmalgamatedGroup.AmalgamatedEmbeddingClosureData` no longer carries
  `AmbientGL`, `embedding`, `GenericGroup`, `originalGenericGroup`,
  `SchematicClosure`, `groupImage`, `closureMinimality` or
  `flatGenericDensity`.  It carries an actual `AffineGroupHopf` ambient group,
  a `HopfIdeal` cutting out the amalgamated group, an explicit `Module.Flat`
  input, and a `HopfIdeal` of the *constructed* generic fibre.  The schematic
  closure is the contracted ideal, and
  `amalgamatedGroup_eq_schematicClosure` is a theorem proved by
  extension–contraction plus saturation.
- The identification of the closed subgroup with the descended affine group,
  `descendedCoordEquiv`, is a **bialgebra** equivalence (`≃ₐc[R]`).  A bare
  `AlgEquiv` would identify only the underlying affine schemes; the
  algebra-level equivalence used by the quotient lemmas is derived
  (`descendedCoordAlgEquiv`), and a gate regression fails the build if the
  field is weakened.
- Source-fidelity classification: `AmalgamatedEmbeddingClosureData` is
  *type-faithful*.  It is **not** a first-principles proof of flat schematic
  closure: the Hopf closed-subgroup realization of the descended group, its
  flatness, and the generic-fibre comparison are supplied inputs, and coideal
  descent is transported from the supplied Hopf ideal across the proved
  closure equality rather than derived from contraction.
- Scope correction: `GenericReductivityHypothesis` / `genericReductivity` are
  renamed `GenericIdealRadicalityHypothesis` / `genericIdealRadicality`.  The
  structure formalizes only radicality of the generic-fibre Hopf ideal — one
  consequence of reductivity along `reductive ⇒ smooth ⇒ reduced ⇒ radical` —
  and is consumed by `genericFibreSubgroup_isReduced`.  Reductivity itself
  remains external mathematics.
- Reports: `PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md`,
  `POST_PUBLIC_AE3_HOSTILE_AUDIT.md`.


## Source-exact `O` / `π`-localization base spine (2026-08-13)

- `RequestProject/Conditional/AE3PiLocalizationBase.lean` records the base
  layers of Vasiu §4.3.4 and §4.3.6(3): `O` a discrete valuation ring with a
  uniformizer `π` (represented by Mathlib's `Irreducible π`, since Mathlib
  deliberately defines no `Uniformizer`), the noetherian integral local
  `O`-algebra `R₀`, and the noetherian reduced local `O`-algebra `R`.
- The source's generic objects at this stage are the `π`-localizations
  `R₀[1/π]`, `R[1/π]`, `(R/I_i)[1/π]`, `(R/(I_i+I_j))[1/π]`, realized as
  `Localization.Away (algebraMap O · π)`.  Every transition map is constructed
  with `IsLocalization.map` and every square is a theorem
  (`IsLocalization.map_comp`); none is a structure field.  No fraction field is
  attached to the reduced ring `R`.
- `StrictHenselianSourceExtension` / `StrictHenselianRLayer` are an explicit
  **Target-O external construction boundary**: pinned Mathlib has no
  strict-henselization construction and no universal property, so only fixed
  standard consequences of the actual `algebraMap R₀ R` (injective, local,
  faithfully flat) and of `R` (`HenselianLocalRing`, separably closed residue
  field) are available.  An inhabitant is strictly weaker than the source
  hypothesis "`R = R₀^{sh}`".
- The public corrected-AE.3 package is **not** repaired by this round: its
  single `Frac(R)` generic-fibre layer is still present (see
  `GLOBAL_SOURCE_TYPE_CENSUS.md` §10.2).
- Report: `AE3_O_PI_LOCALIZATION_IMPLEMENTATION_REPORT.md`.


## Source-exact `M₀ → M` module layer (2026-08-14)

- `RequestProject/Conditional/AE3ModuleBase.lean` records the free-module layer
  of Vasiu §4.3.6(3): `M₀` a free `R₀`-module of finite rank and
  `M := R ⊗[R₀] M₀`, so that "`M` is obtained by extension of scalars from a
  free `R₀`-module `M₀`" is a construction.  Freeness, finiteness, the rank and
  a basis of `M` are derived from `M₀`, and `M₀ → M` is injective whenever `R`
  is a faithfully flat `R₀`-algebra.
- When a module `M` is given in advance, `ScalarExtensionPresentation` carries
  exactly one field: an actual `R ⊗[R₀] M₀ ≃ₗ[R] M`.  No proposition of the
  form "there exists an extension of scalars" is used anywhere; every transport
  (free, finite, rank, basis) goes through the isomorphism.
- `M₀[1/π]` and `M[1/π]` are base changes along the `π`-localizations of the
  base spine, and the source's identification
  `M[1/π] ≃ R[1/π] ⊗_{R₀} M₀ ≃ R[1/π] ⊗_{R₀[1/π]} M₀[1/π]` — the module-level
  content of "`H′` is the pull back of `H′₀`" — is a pair of constructed
  isomorphisms, not a hypothesis.  The component modules `M ⊗_R R/I_i` and
  `M ⊗_R R/(I_i+I_j)` are likewise identified with base changes of `M₀`.
- The projector `Π` of `End(M)` is an idempotent endomorphism; the direct sum
  decomposition `End(M) = Lie ⊕ Ker(Π)` is proved from idempotence, and
  idempotence together with the splitting is proved to survive every base
  change of the source (`R[1/π]`, `R/I_i`, `R/(I_i+I_j)`), the transported
  projector being `LinearMap.baseChange` rather than a new datum.
- Not formalized, and stated as such: `GL(M)`, `GL(M₀)_{R₀[1/π]}`, `H′`, `H′₀`,
  `Lie[1/π] = Lie(H′)` and the `H′`-invariance of `Π` — all blocked by the
  missing `GL` affine-group constructor (Target-O).  `Frac(R₀)` is deliberately
  absent from this layer.
- The public corrected-AE.3 package is **not** repaired by this round either.
- Report: `AE3_MODULE_LAYER_IMPLEMENTATION_REPORT.md`.


## Public §4.3.6 fraction-field deconflation (2026-08-14, O2)

- The public corrected-AE.3 package is now repaired on the point recorded in
  the two preceding entries.  `VasiuICM.VasiuAE3ActualSourceData` and
  `VasiuICM.FiniteAffineAmalgamDiagram.AmalgamatedEmbeddingClosureData` no
  longer carry `domainR : IsDomain R` or a fraction field
  `K`/`fieldK`/`algebraRK`/`fractionRingRK`.  Vasiu's `R` in §4.3.6(3) is the
  strict henselization of the integral local ring `R₀`: it is *reduced*,
  generally with several minimal primes — that is exactly what the chart ideals
  `I_i` describe — and it has no fraction field.
- Both carriers now record the `O`/`π` layer of §4.3.4 (`O`, `commRingO`, `π`,
  the `O`-algebra structures, `reducedR : IsReduced R`, and
  `pi_mem_nonZeroDivisors : algebraMap O R π ∈ nonZeroDivisors R`).  Their
  generic Hopf ideals are indexed over `PiLocalizationBase.RPiLocalization O π R`
  = `R[1/π]`, through the canonical maps of the base spine and never through a
  caller-selected localization.
- `RequestProject/Concrete/PiLocalizedFibre.lean` and
  `RequestProject/Conditional/AE3PiSchematicClosure.lean` provide the §4.3.6(3)
  extension–contraction and schematic-closure layer for a reduced base:
  `PiGenericFibreSubgroupData`, `PiContractedClosureData`,
  `PiFlatClosureGroupData`.  Injectivity of `R → R[1/π]`, which the
  fraction-field layer got from `IsFractionRing.injective`, comes here from the
  regularity of the uniformizer; that hypothesis is itself justified by
  `PiLocalizationBase.pi_mem_nonZeroDivisors_of_flat` (flatness over the
  discrete valuation ring `O`).
- The §4.3.7(3) integral-domain library — `GenericFibreSubgroupData`,
  `ContractedClosureData`, `FlatClosureGroupData`, `ReductiveClosureTarget`,
  `GenericFibreLocalization`, `AffineGroupHopf.genericFibre`/`toGenericFibre` —
  is preserved unchanged.  It is legitimate mathematics for an integral base
  `A` with `F = Frac(A)`, and is now *quarantined* from the source-facing
  §4.3.6 modules by a regression guard rather than deleted.  `R₀` keeps
  `IsDomain R₀`, so `Frac(R₀)` remains available as a separate, distinct type;
  `Frac(R₀)`, `R₀[1/π]` and `R[1/π]` are never identified.
- Still external and deferred to O3: the source relation "`H'` is the pullback
  of `H₀'` along `R₀[1/π] → R[1/π]`".  At O2 the generic group-like data are
  honest external source data over the correct bases; no predicate pretends to
  establish the base-change relation, and no `GL(M)`/`GL(M₀)` constructor was
  invented.
- Report: `AE3_PUBLIC_FRAC_R_DECONFLATION_REPORT.md`.

## Va3 6.2.3 at the corrected compact open subgroup `H₀⁺` (2026-09-17)

The fields `H`, `R`, `P`, `G` of [Va3, Lemma 6.2.3] are now implemented at the
corrected compact open subgroup

`𝒽₀ = H₀⁺ = ⟨K(3), δ⟩`,

over the unchanged ambient prime-to-`p` Hecke group
`G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` with its unchanged full action.  The principal
level-three implementations (`va3HFull`, `va3RFull`, `va3PFull`,
`va3SourceDataProducerFullHecke`) are kept as a regression recording that
`K(3)` was the wrong compact open subgroup, and are no longer counted.

* **Field `H`** (`va3TargetComponentStabilizerDataHCorrected`): the ambient
  group and the ambient action are the actual ones; the toric class-set
  computation is used only to identify which connected component is preserved
  (there is one), so the stabilizer is the whole group.  The action of `𝒽₀` is
  *not* trivial: the deck lift `δ ∈ 𝒽₀` acts by a non-identity automorphism of
  the selected component, and hence of `𝒞_p`.
* **Field `R`** (`va3TargetComponentCompactQuotientDataRCorrected`): the
  two-stage quotient of [Va3, §3.4.5],
  `𝒞_p ⟶ 𝒞_p/K(3) ⟶ (𝒞_p/K(3))/(H₀⁺/K(3))`.  The first stage is the identity
  (`K(3) ⊆ ker` of the constructed level-three determinant character); the
  second is the actual order-two deck quotient.  The projection is **not**
  produced by `quotientOfTrivialAction`, and it is provably not invertible.
* **Field `P`** (`va3FiniteAdelicMapCompatibilityPCorrected`): the full
  finite-adelic homomorphism `G₂(𝔸_f) ⟶ G^{ad}(𝔸_f)`, defined on the whole
  group.  **Frozen-field meaning, stated explicitly:** the clause consumed
  downstream is *not* literal inclusion of `𝒽₀` in the kernel of that
  homomorphism (which is impossible for this ambient group — the kernel is
  central and contains no open subgroup) but the finite-level requirement

  `image(H₀⁺) ≤ ambient finite level`,

  formalized as `fullFiniteAdelicMap_correctedCompactOpen_mem` for the explicit
  level `correctedAdjointFiniteLevel = K^{ad}(3) ⊔ ⟨image δ⟩`, which
  `correctedAdjointFiniteLevel_eq_sup_image` identifies with the adjoint
  principal level three enlarged by the image of `H₀⁺` and by nothing more.
  The ambient integral model must therefore be taken at that enlarged adjoint
  level; this is the source datum `hbaseLevel` of
  `Va3CorrectedHeckeInputs`.
* **Field `G`** (`va3GCorrected`): Va3 3.2.14 at the corrected compact level,
  obtained from the generic identification of `𝒞_p/H₀⁺` with the selected
  component of the ambient adjoint model (`IsIso ⟹ open immersion and closed
  immersion`).  The former obstruction theorem
  (`isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck`,
  `va3GFull_isEmpty`) requires `IsIso R.proj`, which is false at the corrected
  level (`va3RCorrected_proj_not_isIso`), so it no longer applies; it is
  retained only as the regression that principal `K(3)` was the wrong choice.
* **Full-carrier consistency**: the corrected finite quotient is exhibited as
  the second stage of the tower of the *full* prime-to-`p` object already
  encoded by `ModularPrimeToPICM` — `𝓜 ⟶ 𝓜/H^p(3) ⟶ (𝓜/H^p(3))/(H₀⁺/K(3))`
  (`fullCarrierCorrectedProj`, `fullCarrierCorrectedProj_existsUnique`).  No
  second tower is introduced.

Producer: `va3SourceDataProducerCorrected` — **14 of the 17 fields internal**
(`E`, `C`, `I`, `A`, `hrestrict`, `N`, `hp2`, `K`, `Q`, `SFF`, `H`, `R`, `P`,
`G`); caller fields `T`, `F`, `V`.  Report:
`VA3_CORRECTED_LEVEL_HRPG_ROUND_REPORT.md`.
