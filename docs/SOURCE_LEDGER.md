> **Ledger status (2026-11-20):** this file was last updated 2026-09-05; the root [`SOURCE_LEDGER.md`](../SOURCE_LEDGER.md) has later entries (through 2026-09-19) and is authoritative for new entries. The two ledgers are kept separate, not merged.

> **2026-09-05 CONTRACT CHECKPOINT.** The `4e159af` audit invalidates the old
> special-pair/reciprocity specification. Subgroup fixedness is not Hodge
> factorization; a supplied surjective homomorphism is not a proved Artin map.
> See `docs/CANONICAL_MODEL_CONTRACT_REPAIR.md` and the current frontier. The
> actual centralizer Hodge lift and identity/scalar exclusions are now proved.
> The actual standard cocharacter's coefficient field is proved to be Q(i),
> with finite dimensionality and its explicit Galois fixing subgroup. The
> standard represented torus splitting and positive represented-pair producer
> are proved. Cocharacter descent, reflex norm, and the finite-level Artin
> adapter remain open; these are not supplied assumptions disguised as producers. The
> valid FLT ports and coordinate-moduli results are retained at their stated
> narrow types. No modular Va3 source field was produced by their integration.

> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

> **REVISION 5.5 CORRECTION (2026-08-30).**  Historical entries below that
> claim `VasiuTheorem6511b`, `AbelianTypeRealization`,
> `sourceFaithfulBoundary`, or a proved specialized reductivity theorem are
> superseded.  The universal derived-isogeny carrier was malformed because its
> `derived` subgroup was caller selected; it has been removed from the modular
> path.  The exact closure currently has only
> `HasCompleteSplitA1Presentation`.  Genuine reductivity,
> unramifiedness of the three fixed modular groups, and hyperspeciality of the
> named `Q_p` levels are open source dependencies.  `IntegralModelAtP` proves
> flatness plus the generic-fibre isomorphism only.  The full-level `j`-line is
> auxiliary; the production finite-etale tower is planned at a neat level
> `N >= 3`, and canonical reciprocity must quantify over all relevant special
> pairs.

# Source ledger — iteration 16 update

Direct source `sources/GST_src/ST.tex` audited for the completed local base (see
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
`sources/GST_src/ST.tex` (a single plain-TeX file, 3525 lines), and the results required
by the protocol have been transcribed below and audited in `GST_8_2_AUDIT.md`.
Every prior occurrence of `GST — not supplied` / `[monograph — not supplied]` has
been corrected in `SOURCE_LEDGER.md`, `LEDGER.md`, and `MOONEN_AUDIT.md`.

Ben Moonen's exposition `[Mo]` is discussed inside `GST` §8.2.5 (a critique of
its Propositions 3.10/3.18/3.22 and Corollary 3.23) but is not itself a supplied
file.  Deligne's characteristic-zero canonical-model theory `[De2]` is likewise
cited but outside the repository.

## 1. Transcribed `GST` results (`sources/GST_src/ST.tex`)

All line numbers refer to `sources/GST_src/ST.tex`; §8.2 is page 151 of the manuscript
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
| SGA 2 `[Gr2, Exp. X, Thm. 3.4(i)]` | Zariski–Nagata purity | `ZariskiNagataPurityConsequence` | Conditional-standard |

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
- The source's faithful-flatness relations are exactly `O → R` and `R₀ → R`.
  Injectivity of `O → R₀` is derived from faithful flatness of `O → R` and the
  scalar tower `O → R₀ → R`; no third faithful-flatness hypothesis on
  `O → R₀` is introduced.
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

## Source-exact `M₀ → M` module spine (2026-08-14)

- `RequestProject/Conditional/AE3ModuleBaseChange.lean` defines the source's
  ambient module as the actual scalar extension
  `M := TensorProduct R₀ R M₀`; it does not introduce an independent module
  plus a proposition saying that the two are related.
- Freeness and finite generation of `M` over `R` are derived from freeness and
  finite generation of `M₀` over `R₀` by the pinned Mathlib instances.
- `M₀[1/π]` and `M[1/π]` are literal tensor extensions to the localization
  rings built in `AE3PiLocalizationBase.lean`.  The canonical equivalence
  between the two routes to `R[1/π]` is constructed from
  `TensorProduct.AlgebraTensorModule.cancelBaseChange`.
- Projectors are transported with `LinearMap.baseChange`; idempotence and the
  two-step/direct-base-change conjugacy are theorems, not caller-supplied
  compatibility fields.
- This round is additive and does not repair the old public AE.3 package's
  `Frac(R)` layer.  That deconflation is the next serialized prompt.
- Report: `AE3_MODULE_BASE_CHANGE_IMPLEMENTATION_REPORT.md`.

## Corrected-AE.3 / §4.3.7 fraction-field deconflation (2026-08-14)

- `VasiuAE3ActualSourceData` now records `IsReduced R`, not `IsDomain R`.
  Its `Frac(R)` carrier and instances, generic Hopf ideal, radicality field,
  contraction input, and schematic-closure declarations have been retired.
- The genuine integral-domain fraction-field mathematics is preserved under
  `VasiuICM.IntegralFractionFieldClosure`, a scope-accurate façade over
  `GenericFibreSubgroupData` and the proved extension–contraction library.  It
  is explicitly classified as Vasiu §4.3.7(3), not the π-localized generic
  layer of corrected AE.3 §4.3.6(3).
- `GenericIdealRadicalityHypothesis` is now namespaced in that standalone
  library and consumed there by the reduced-coordinate-algebra theorem; no
  field-level radicality hypothesis remains in the public AE.3 source package.
- The protected Vasiu/Moonen endpoint signatures remain available, but their
  separate `AmalgamatedEmbeddingClosureData` argument and final contraction
  conjunct are classified as a **legacy §4.3.7 auxiliary**.  Prompt 8 split
  it from the two new reduced-base public endpoints.
- Report: `AE3_FRACTION_FIELD_DECONFLATION_REPORT.md`.

## Corrected-AE.3 `H₀' → H'` π-localized group spine (2026-08-14)

- `RequestProject/Conditional/AE3PiLocalizedGroup.lean` takes the source's
  represented ambient and actual closed subgroup `H₀'` over `R₀[1/π]` as
  data, then constructs the ambient over `R[1/π]` and `H'` by affine-group
  and closed-subgroup base change.
- The defining Hopf ideal of `H'` is the base-changed ideal by definition, and
  the point-level membership equivalence is proved for every
  `R[1/π]`-algebra.
- `M₀[1/π]`, `M`, `M[1/π]`, and the two-route comparison reuse the actual
  tensor constructions of Prompt 3.  The integral projector is transported
  along the same localization map; both idempotence statements are theorems.
- The initial ambient is an explicit Target-O source-data boundary: neither
  Mathlib nor this project constructs the coordinate Hopf algebra of `GL(M)`.
  No fake constructor or detached `IsReductive` predicate was added.
- **Supersession note (2026-08-15):** the preceding sentence records the
  Prompt-5 checkpoint as it stood on 2026-08-14.  The finite-free, based case
  is now represented by `PiLocalizedAE3Group.FreeSourceData` and the
  determinant-localized Hopf algebra `GeneralLinearCoordinate.affineGroup`;
  the new scalar-extension comparison is a `BialgEquiv`.  Generic
  `SourceData` remains as a compatibility carrier, and the source-wide ambient
  comparison has not been eliminated.
- Prompt 6 subsequently added component-family load-bearing data, component
  generic pullbacks, and local closures over the actual quotient rings.
- Report: `AE3_PI_LOCALIZED_GROUP_IMPLEMENTATION_REPORT.md`.

## Represented `GL` base change and constructed π-closure input (2026-08-15)

- `RequestProject/Concrete/GeneralLinearBaseChange.lean` proves that the
  scalar-extension equivalence
  `S ⊗[R] Coordinate n R ≃ₐ[S] Coordinate n S` preserves counit and
  comultiplication, and packages it as
  `coordinateBaseChangeBialgEquiv :
  S ⊗[R] Coordinate n R ≃ₐc[S] Coordinate n S`.  Thus represented `GL_n`
  commutes with scalar extension as an affine group, not merely as an affine
  scheme or at the level of points.
- `PiLocalizedAE3Group.FreeSourceData` uses a genuine finite basis of `M₀` to
  construct the initial ambient as the represented `GL_Index` over
  `R₀[1/π]`.  Its `HPrime` is still definitionally the base change of the
  supplied actual closed subgroup `H0Prime`.
- `RequestProject/Conditional/AE3ConstructedPiClosure.lean` introduces one
  remaining Target-O comparison, `ambientGenericEquiv`, between the coordinate
  Hopf algebra containing the constructed `HPrime` and the localized ambient
  of the legacy corrected-AE.3 package.  This comparison is a `BialgEquiv`;
  no generic Hopf ideal or localized subgroup is independently selectable.
- `genericIdeal` is the image of `HPrime.ideal` under that equivalence;
  `genericSubgroup`, `closureInput`, and `schematicClosureIdeal` are
  definitions.  `closureInput_genericFibre` proves that extending the
  contracted ideal recovers precisely the transported `HPrime` ideal.
- The contraction becomes an actual closed subgroup through `closedSubgroup`
  only after evidence of `HasHopfClosure` (the coideal-descent condition) is
  supplied.  The existing π-localized closure library derives that evidence
  from flatness of both the contracted quotient and the prescribed generic
  subgroup, but this milestone does **not** prove those flatness statements or
  reductivity.
- **Supersession note (2026-08-15):**
  `RequestProject/Conditional/AE3ConstructedPiFlatClosure.lean` removes the
  prescribed generic subgroup's flatness as an independent input on the
  constructed path.  `H0PrimeFlat` is the explicit source hypothesis
  `Module.Flat (R₀[1/π]) O(H₀')`;
  `ClosedSubgroup.baseChange_toAffineGroup_flat` transports it to the actual
  base change `HPrime`; and `genericQuotientEquiv` transports it through the
  supplied ambient `BialgEquiv`.  The resulting theorem is
  `genericFibreFlat_of_H0PrimeFlat`.
- `flatClosureDataOfH0PrimeFlat` still requires
  `Module.Flat R closureInput.closureQuotient`.  Neither that contracted
  quotient flatness nor `H0PrimeFlat` is proved here.  Therefore the
  Hopf-closure package is still conditional, and reductivity remains wholly
  open; this update is a flatness-transport theorem, not a reductivity result.
- The canonical represented-`GL` base-change equivalence and the supplied
  `ambientGenericEquiv` are not yet the same construction: the latter remains
  necessary because `VasiuAE3ActualSourceData.AmbientGroup` is still packaged
  independently.  Target O and Target M therefore remain open.
- Report: `AE3_CONSTRUCTED_PI_CLOSURE_IMPLEMENTATION_REPORT.md`.
- Flatness-transport update:
  `AE3_CONSTRUCTED_PI_FLAT_CLOSURE_IMPLEMENTATION_REPORT.md`.
- **Fully represented supersession (2026-08-15):**
  `RequestProject/Conditional/AE3RepresentedPiClosure.lean` constructs the
  integral ambient as `GeneralLinearCoordinate.affineGroup G.Index R` and
  constructs its generic comparison by composing the two canonical
  `coordinateBaseChangeBialgEquiv`s through direct
  `GL_G.Index/R[1/π]`.  Consequently neither
  `VasiuAE3ActualSourceData.AmbientGroup` nor a supplied
  `ambientGenericEquiv` occurs on this path.
- The represented `genericIdeal` is transported from the actual
  `PiLocalizedAE3Group.HPrime.ideal`; `closureInput`,
  `schematicClosureIdeal`, generic-fibre recovery, and the conditional closed
  subgroup are derived declarations.
- `H0PrimeFlat_of_smooth` uses the standard `Algebra.Smooth.flat` theorem.
  The project has not proved that the actual `H0Prime` is smooth.
  `flatClosureDataOfH0PrimeFlat` also continues to require explicit flatness
  of the contracted integral quotient.  No unconditional Hopf closure,
  flatness, or reductivity follows from this milestone.
- The field-free construction has not yet migrated the component, overlap,
  global, or protected legacy corrected-AE.3 consumers; their independently
  packaged ambient comparisons remain open Target-O work.
- Report: `AE3_REPRESENTED_PI_CLOSURE_IMPLEMENTATION_REPORT.md`.

## Corrected-AE.3 component groups over `R/I_i` (2026-08-14)

- `RequestProject/Conditional/AE3ComponentGroups.lean` consumes the actual
  `ComponentIdealFamily`; its codimension-zero-prime condition and literal
  cover equation `⨅ I_i = ⊥` are therefore load-bearing.
- The canonical map `R[1/π] → (R/I_i)[1/π]` constructs both the component
  generic ambient and the pullback of `H'` by affine-group and
  closed-subgroup base change.
- `ComponentClosureData.LocalAmbient i` and `HLocal i` are actual represented
  objects over the quotient `R/I_i`; `LocalCoordinateAlgebra i` is the
  subgroup's own coordinate algebra over that base.
- The source closure boundary is stated as an actual bialgebra equivalence of
  localized ambients and equality of the transported local Hopf ideal with
  the constructed generic-component ideal.  These fields are typed Target-O
  inputs, not a claim that Zariski closure has been constructed.
- The old global-`R` component fields remain only for compatibility with the
  protected legacy endpoint.  Prompts 7–8 migrated the new overlap and global
  consumers to the corrected carrier.
- Report: `AE3_COMPONENT_GROUPS_IMPLEMENTATION_REPORT.md`.

### Represented component π-closure supersession (2026-08-15)

- `RequestProject/Conditional/AE3ComponentPiRegularity.lean` derives
  `IsCodimensionZeroComponentIdeal.isRadical` and reducedness of `R/I_i` from
  the literal intersection-of-minimal-primes condition.  Its
  `quotient_mk_mem_nonZeroDivisors` theorem proves that ambient regular
  elements remain regular modulo such an ideal.
- `ComponentIdealFamily.pi_mem_nonZeroDivisors_componentBase` combines that
  quotient theorem with flatness of `R` over the domain `O`.  Thus the image
  of an irreducible `π` is regular on every component base without assuming
  flatness of `R/I_i` over `O`.
- `RequestProject/Conditional/AE3RepresentedComponentPiClosure.lean`
  constructs `integralAmbient i` as represented `GL_G.Index/(R/I_i)`.
  `ambientGenericEquiv i` is built from the affine-group base-change tower
  comparison and the two canonical represented-`GL` base-change
  `BialgEquiv`s; it is not a supplied comparison field.
- `genericIdeal`, `closureInput`, and `schematicClosureIdeal` are constructed
  chartwise.  `closureInput_genericFibre` proves recovery of the transported
  generic ideal.  A closed subgroup still requires the actual
  `HasHopfClosure i` coideal-descent evidence.
- `genericFibreFlat_of_H0PrimeFlat` transports coordinate flatness of the
  actual `H0Prime` through `HPrime`, the component base change, and
  `genericQuotientEquiv`.  `flatClosureDataOfH0PrimeFlat` still requires
  `Module.Flat (R/I_i) closureInput.closureQuotient` for the contracted chart
  quotient.
- No decorative reductivity predicate is introduced.  Reductivity is open,
  as are Hopf coideal descent/contracted-quotient flatness, comparison of the
  chart contraction with the global contraction, pairwise-overlap
  compatibility, and global/legacy migration.  This is a narrow P2 advance,
  not completion of P2 or Target O.
- Verification: both the component regularity module and the represented
  component adapter pass focused Lean checks.  The adapter emits only three
  unused-section-variable linter warnings.
- Report: `AE3_REPRESENTED_COMPONENT_PI_CLOSURE_IMPLEMENTATION_REPORT.md`.

### Represented component/global migration continuation (2026-08-15)

- `AE3RepresentedComponentMigration.toComponentClosureData` constructs the
  old four-field component package from actual chart contractions, relative
  only to their `PiContractedClosureData` proofs.
- `toComponentClosureDataOfFlat` derives those proofs from actual source
  flatness and actual flatness of every contracted chart quotient.
- `AE3RepresentedOverlapMigration.commonAmbientData` constructs the common
  overlap ambient and both comparisons from represented `GL` scalar extension;
  no ambient comparison remains supplied on this path.
- `AffineGroupHopf.IsSmooth` is the actual `Algebra.Smooth` property of the
  coordinate algebra.  `QuotientCoverDescentTheorems` no longer contains an
  `IsSmoothAffineGroup` predicate field.  Reductivity remains external because
  the pinned library has no reductive group-scheme notion.
- Report: `AE3_REPRESENTED_COMPONENT_MIGRATION_REPORT.md`.

### P2 root, contracted-flatness, overlap, and equalizer supersession (2026-08-15)

- `RequestProject/Conditional/AE3H0PrimeRootBigCellSmoothness.lean` records the
  exact represented route from the corrected root/big-cell argument to the
  actual source group.  `H0PrimeRootBigCell.Certificate` requires the actual
  root, torus, and big-cell maps to factor through `H0Prime`, a smooth torus,
  and a family of principal translates whose elements span `⊤` and whose
  induced localization maps are bijective.  The certificate has no chosen
  smoothness/flatness conclusion.  `Certificate.H0PrimeSmooth` derives
  `Algebra.Smooth` for the actual coordinate quotient and
  `Certificate.H0PrimeFlat` derives the precise represented-closure flatness
  proposition.
- Source classification: this is a concrete consumer for the SGA 3 root and
  big-cell argument in corrected `PC` §4.  Construction of the certificate
  from the branch-specific normalized roots, common torus, big-cell open, and
  translate cover is still `OPEN`; smoothness/flatness is `VERIFIED` from that
  evidence, not unconditional.
- `RequestProject/Conditional/AE3ContractedQuotientFlatness.lean` supplies two
  honest criteria for the actual contracted quotient:
  `PiContractedQuotientFlatness.flat_of_smooth` and
  `flat_of_maximalLocalizationFree`.  The latter localizes at every genuine
  maximal ideal of the genuine base and assumes freeness of the resulting
  localized module; `maximalLocalizationFree_of_free` proves non-vacuity.
  Global and chartwise `flatClosureDataOfH0PrimeFlatOfSmooth` and
  `flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree` feed the existing
  flat-closure/coideal theorem.  Proving either criterion, or constructing a
  root-built principal cover, for the actual target quotients remains `OPEN`.
- `RequestProject/Conditional/AE3RepresentedOverlapRecovery.lean` proves
  `reducedGroups_equal_of_full` and constructs
  `toReducedEqualityDataOfFull`.  Equality on the full overlap is simply
  preserved by base change to the reduced overlap; a second reduced big-cell
  comparison is not a mathematical input on this path.
  `AE3RepresentedGlobalInput.toINDTwoComponentData` consequently takes only
  `FullBigCellEvidence` and constructs the legacy reduced and thickening
  packages.  Constructing `FullBigCellEvidence` from normalized roots, common
  torus, the represented SGA 3 theorem, and the actual pullbacks remains
  `OPEN`.
- `RequestProject/Conditional/AE3RepresentedEqualizerEffectivity.lean`
  constructs `localDescentData`, the canonical equalizer coordinate
  equivalence, all evaluation bialgebra maps, and
  `toAffineGroupDescentEffectivity`.  Thus the descended represented group and
  its pullbacks are functions of the actual compatible-family equalizer.
  `CorrectedAE3Global.GlobalAmalgamationData.ofRepresentedEqualizer` uses this
  construction, so `localData_of_overlap` and `effectivity_of_overlap` are not
  independently supplied for a represented-pilot diagram.
- Exact remaining effectivity boundary: construct
  `EqualizerHopfDescent`—a finite-type Hopf structure on the equalizer
  compatible with its pre-existing subalgebra structure—and prove
  `EqualizerEvaluationCompatibility`.  This is the tensor-equalizer exactness
  needed for componentwise comultiplication to land in `E ⊗ E`.  Construction
  of the represented pilot from the actual component/overlap diagram,
  reductivity descent, componentwise closed embedding, and strict-henselian
  descent remain `OPEN`.
- Report: `AE3_P2_ROOT_FLATNESS_EFFECTIVITY_PROGRESS_REPORT.md`.  This dated
  supersession narrows P2's remaining boundaries; it does not mark P2, Target
  O, or Target M complete.

### P2 quotient-indexed amalgam and descent correction (2026-08-15)

- **Carrier correction (`SOURCE_RESOLVED` / construction `VERIFIED` from its
  inputs).**  The old `AE3RepresentedAmalgamPilot` has all local groups over a
  common base and therefore cannot receive the actual §4.3.6(3) groups over
  `R/I_i` and `R/(I_i+I_j)`.  It remains a valid historical common-base pilot,
  but is superseded on the component path by
  `AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram` in
  `AE3RepresentedQuotientAmalgam.lean`.  The new carrier constructs
  `leftGroup`, `rightGroup`, `overlapGroup`, `restrictLeft`, `restrictRight`,
  `coordinateEqualizer`, and `baseEqualizerEquiv` from the actual component
  closures and `FullBigCellEvidence`.
- **Two-ideal scalar effectivity (`VERIFIED`).**
  `TwoIdealQuotientEqualizer.baseEquivCompatible` identifies `R` with the
  compatible pairs in `R/I × R/J` when `I ∩ J = 0`.
  `ComponentIdealFamily.baseEquivTwoComponentEqualizer` derives that
  intersection equation from the exhaustive two-component family and applies
  the theorem.  This proves the scalar equalizer only; it does not imply that
  tensor products preserve the coordinate equalizer.
- **Finite-free source entry (`VERIFIED` construction).**
  `PiLocalizedAE3Group.FiniteFreeSourceData.toFreeSourceData` uses
  `Module.Free.chooseBasis` under `Module.Free` and `Module.Finite`.  It removes
  a caller-selected basis while retaining the actual `H0Prime` and projector.
  Invariance of the coordinate presentation under arbitrary basis change is
  not claimed.
- **Generic-to-contracted factorization (`VERIFIED`).**
  `PiGenericFibreSubgroupData.contractedIdeal_le_ker_of_localized` proves the
  extension--contraction kernel inclusion from a compatible localized map,
  injectivity of the target localization, and generic-ideal annihilation.
  `quotientRingHomOfLocalized` and `quotientAlgHomOfLocalized` construct the
  corresponding actual quotient maps.
- **Root/big-cell certificate reduction (`VERIFIED` derivation, construction
  `OPEN`).**  `rootTorusRootMap_annihilates` derives the big-cell
  factorization from actual root and torus factorizations, so
  `H0PrimeRootBigCell.Certificate` no longer stores a separate big-cell
  annihilation field.  `rootFactors_of_ideal_le_rootSubgroups` consumes actual
  represented-root subgroup containment, while
  `Certificate.H0Prime_eq_subgroup₂` gives an actual closed-subgroup equality
  from common torus and dense-big-cell data.  Constructing the containment,
  torus, and principal translate cover in each corrected source branch remains
  `OPEN`; no reductivity conclusion is present.
- **Tensor lift (`VERIFIED` from effectivity; target effectivity `OPEN`).**
  `TensorTargetDescent.effectivity_of_inRange_of_jointlyInjective` isolates
  exact range and joint-injectivity conditions and `liftAlgHom` constructs the
  unique lifted comultiplication.  `QuotientIndexedTensorDescent` specializes
  to the correct chart target `B_i ⊗[ R/I_i ] B_i`.  The actual quotient
  coordinate equalizer still lacks its constructed global `R`-algebra and
  evaluation package, and neither the range nor joint-injectivity theorem has
  been proved for it.  Triple-tensor/coassociativity compatibility and finite
  type remain `OPEN`.
- **Integral source closure (`VERIFIED` construction conditional on actual
  flatness/coideal evidence).**
  The declarations `AE3RepresentedIntegralH0Closure.integralAmbient0`,
  `ambientGenericEquiv`, `genericIdeal`, `closureInput`, and
  `schematicClosureIdeal` construct the integral `R₀` contraction.
  `closedSubgroup_genericIdeal_eq` proves the generic identity once
  `HasHopfClosure` is supplied; actual contracted-quotient flatness or
  smoothness remains `OPEN`.
- **Strict-henselian adapter (`VERIFIED` construction; source theorems
  `OPEN`/`STANDARD_IMPORT`).**
  `CorrectedAE3Global.representedStrictHenselianDescentBoundary` fills the
  legacy ambient, integral closure, generic comparison, and generic-ideal
  identity.  It still requires the actual global comparison and the standard
  faithfully-flat/strict-henselian reductivity descent theorem.  It is not a
  reductivity proof.
- Report: `AE3_P2_QUOTIENT_AMALGAM_DESCENT_PROGRESS_REPORT.md`.  P2, Target O,
  and Target M remain open.

### Two-component tensor uniqueness refinement (2026-08-15)

- **Flat component detection (`VERIFIED`).**
  `TwoIdealQuotientEqualizer.flatComponentPair_injective` derives joint
  injectivity of the two quotient base changes of any flat module from the
  actual equation `I ∩ J = 0`.
- **Tensor uniqueness (`VERIFIED`, relative only to ordinary chart
  comparison bijectivity).**
  `TensorTargetDescent.tensorEvaluationsJointlyInjective_of_twoIdeal_flat`
  applies the preceding theorem to `E ⊗[R] E`, with flatness inferred from
  flatness of `E`.  `effectivity_of_inRange_of_twoIdeal_flat` removes the
  former standalone joint-injectivity input.  The ordinary chart comparison
  and its tensor-square comparison are constructed, with tensor injectivity
  derived from ordinary comparison bijectivity.  The latter bijectivity and
  proof that local comultiplications lie in range remain `OPEN`.
- **Actual quotient-coordinate connection (`VERIFIED`).**
  `ScalarExtensionAlgHom` gives the correctly typed cross-base restriction
  interface.  `QuotientIndexedTwoChartDiagram.coordinateScalarMap` constructs
  the global `R`-algebra on the coordinate equalizer, while
  `evaluateLeftData` and `evaluateRightData` construct its two native chart
  evaluations.  `AE3RepresentedQuotientTensorDescent.lean` instantiates the
  cross-base tensor lift and derives its uniqueness from flatness and the
  source intersection equation.  The actual left and right coordinate
  restrictions are surjective by quotient base change.  Only the
  two-ideal/Milnor chart-bijectivity theorem and concrete range theorem—not a
  generic effectivity or injectivity field—remain at this step.

## Corrected-AE.3 overlap groups and nilpotent thickening (2026-08-14)

- `RequestProject/Conditional/AE3OverlapGroups.lean` uses the source-exact
  overlap base `R/(I_i+I_j)`, its nilradical, and its reduced quotient.
- Both component closures are pulled back to that base and transported into
  one represented ambient before equality is stated.
- Nilpotence of the actual nilradical is derived from noetherianity.  Equality
  on the reduced overlap and the SGA3 recovery across the nilpotent thickening
  are kept as separate source inputs; `fullOverlapEquality` consumes both.
- Report: `AE3_OVERLAP_GROUPS_IMPLEMENTATION_REPORT.md`.

## Corrected-AE.3 global amalgamation and endpoint split (2026-08-14)

- `RequestProject/Conditional/AE3GlobalAmalgamation.lean` makes the Prompt-7
  overlap equality load-bearing in the two-component `IND` reduction, affine
  amalgamation, effectivity, and componentwise closed embedding.
- `H_RPrime` is the constructed effectivized group over reduced `R`, not a
  fraction-field contraction.  Its smooth/reductive conclusion is relative to
  the named descent interface.
- The final `R -> R0` step is an explicitly named strict-henselian and
  faithfully-flat boundary indexed by an actual closure over `R0`, its
  localization comparison with `H0Prime`, and its comparison with `H_RPrime`.
- The new Vasiu and Moonen `_reduced_base` endpoints exclude the separate
  §4.3.7(3) auxiliary.  The protected legacy endpoints remain available.
- Report: `AE3_GLOBAL_AMALGAMATION_IMPLEMENTATION_REPORT.md`.

## Va3 §2.4 finite maps and GST §8.2.4 generic functoriality (2026-08-24)

- **Source-exact carrier.**  Va3 §2.4 defines a map `(G₁,X₁) → (G₂,X₂)` as
  an actual group homomorphism taking `X₁` into `X₂`, and calls it finite when
  the induced map on derived groups is an isogeny.  It explicitly warns that
  the resulting Shimura-variety morphism is pro-finite, not a finite scheme
  morphism.  `ShimuraDatumBoundary.MapsDatum`, `ShimuraPairMap`,
  `FiniteShimuraTripleMap`, and `FiniteShimuraQuadrupleMap` now represent that
  definition on actual represented groups, actual derived closed subgroups,
  an actually commuting derived square, actual hyperspecial subgroups, actual
  reflex-field inclusion, and actual primes lying over one another.
- **GST map constructed.**
  `CorrectedPreabelianTransferData.targetToBaseFiniteMap` bundles the carried
  GST §8.2.4 map `(G₂,X₂,H₂p,v₂) → (G,X,H_p,v)` as that finite quadruple map.
  In particular the previously independent `derivedIsogeny` is now required
  to be the restriction of `targetToBase`.
- **Deliberately external cited theorem.**  Construction of canonical Shimura
  varieties is outside the repository.  `ModelGeometryBoundary.finiteMapFunctoriality`
  is the narrow actual-object-indexed boundary for the induced generic
  morphism: functoriality is cited to Deligne `[De2, Cor. 5.4]`, and the
  pro-finite assertion to Va3 §2.4.  Its scheme-level conclusion is
  integrality; quasi-compactness and quasi-separatedness are derived from
  integrality and are not source fields.
- **Lean consequence.**  `CorrectedPreabelianTransferData.targetGenericFunctoriality`
  constructs `D.TargetGenericFunctoriality` from the finite quadruple map.
  `Va3Lemma623TransferTheorem` no longer carries generic functoriality as an
  independent field.
- **First open source step.**  Formalize the strict-henselian connected
  components and the component isomorphism/effective Galois descent in the
  proof of Va3 Lemma 6.2.3 (Va3 lines 4709--4714), before constructing the
  descended open component and transferring EP/ICM.

## Va3 Lemma 6.2.3 strict-henselian component carrier (2026-08-24)

- **Actual common base.** `Va3CommonStrictHenselization D` represents the
  single ring `O_(v₂)^sh = O_(v₁)^sh` used in the last sentence of Va3 Lemma
  6.2.3.  It carries actual arithmetic maps from both reflex-prime local
  rings, henselianity, a separably closed residue field, cartesian generic
  squares, and the exact healthy-test-class base-change theorems.  The source
  leg is constructed as the composite through `O_(v₂)`, and both its integral
  and generic compatibility equations are proved by construction.
- **Deliberately external cited facts.** The etaleness of the actual
  reflex-prime map is retained exactly at Va3's citation `[Mi3, 4.7]`: J. S.
  Milne, *Shimura Varieties and Motives*, Proc. Symp. Pure Math. 55 (1994),
  Part 2, Section 4.7.
  Existence and the standard base-change properties of the strict
  henselization are retained at EGA IV, Section 18.8, together with Va3
  3.2.2(4) and 3.2.3.3 for healthy-regular test schemes.
  Neither boundary contains a connected-component comparison, Galois descent,
  open component, pro-etale factorization, or target-ICM conclusion.
- **Actual component objects.** `SchemeConnectedComponent X` is an actual
  open-and-closed immersion whose underlying range is equal to the genuine
  topological connected component selected by an actual point.
  `SchemeConnectedComponentIsoOver` is an actual scheme isomorphism over the
  common arithmetic base, and its symmetry is proved.
  `Va3StrictHenselianComponentComparison D H g` now states the exact
  comparison object for the actual base-changed Hodge-cover model and the
  already constructed target normalization.  The source model over the
  common strict base is constructed and proved smooth and an ICM by base
  change.
- **First open source step.** Construct
  `Va3StrictHenselianComponentComparison D H
  (D.targetGenericToBaseChange D.targetGenericFunctoriality)` from the finite
  same-adjoint/derived comparison and the effective Galois descent in Va3 line
  4712 (`[Mu1, p. 112]`: D. Mumford, *Abelian Varieties*, Tata Institute /
  Oxford University Press, 1988).  The descent theorem must be indexed by the actual
  Galois extension, actual descent datum, and actual component schemes; it
  must not assume the descended open component or target ICM.

## Va3 Lemma 6.2.3 finite Galois component descent (2026-08-24)

- **Actual source carrier.** `Va3FiniteGaloisBase O` records the selected
  finite Galois base factor used in the reverse implication of Va3 Lemma
  6.2.3: an actual finite etale surjective arithmetic-base morphism, an actual
  finite group acting faithfully by base automorphisms, and the actual
  categorical quotient property.  `Va3GaloisComponentDescentDatum D E`
  selects a genuine represented connected component of the source model over
  that base and equips it with an actual semilinear group action.  The action
  is a group homomorphism, so its multiplication law is the cocycle condition;
  semilinearity is a scheme-morphism equation over the Galois base action.
- **Exact Mumford hypothesis and output.** The datum states that every actual
  group orbit is contained in an actual affine open.  This is the hypothesis
  of `[Mu1, p. 112]`: D. Mumford, *Abelian Varieties*, Chapter III, Section
  12, Theorem 1 (pp. 111--112), on quotients by finite group actions.
  `Va3MumfordGaloisEffectivityTheorem D` is the deliberately external,
  actual-object-indexed boundary for that theorem plus the standard Galois
  pullback identification.  Its output
  `Va3EffectiveGaloisComponentDescent A` contains only the descended component,
  its categorical quotient projection, and the actual base-change isomorphism
  with both compatibility equations.  It contains no target open component,
  pro-etale factorization, EP transfer, or ICM conclusion.
- **Actual Va3 comparison map.** The GST map `G₂ → G` is not the finite map
  between the two quadruples used in Va3 Lemma 6.2.3.  The corrected source
  data now also carries the actual map `G₂ → G₁` produced after Va3's
  toric-part/quasi-fibre-product replacement (3.2.7(3)), its actual datum and
  hyperspecial-level compatibility, and the commuting assertion that its
  derived restriction is the inverse of the carried
  `G₁^der ≅ G₂^der`.  `targetToCoverFiniteMap` bundles it as an actual
  finite Shimura quadruple map, including the transported cover prime, and
  `targetToCoverGenericFunctoriality` constructs its actual integral generic
  Shimura morphism through `[De2, Cor. 5.4]` and Va3 §2.4.
- **Generic components at Va3 line 4712.** `Va3GenericComponentComparison D E`
  contains genuine connected components after extension to the actual finite
  Galois field and an actual component isomorphism whose commuting equation
  says it is the restriction of the base-changed finite Shimura morphism.  It
  also states geometric connectedness of the auxiliary-cover component as an
  actual `geometrically ConnectedSpace` morphism property.
  `Va3Remarks3214And3215ComponentTheorem D` is the deliberately external,
  actual-object-indexed boundary for Va3 3.2.14--3.2.15, whose proof is the
  `ℤ_(p)` variant of Deligne `[De1, 1.15]`; it stops before any Galois
  action or descent conclusion.
- **First open source step.** Use the source model's actual EP to extend the
  generic Galois action on the selected component, prove the semilinearity and
  cocycle equations by EP uniqueness, and verify Mumford's affine-orbit
  condition.
  Applying the effectivity boundary will then produce the descended component
  to compare with the target normalization and, after strict henselization,
  construct `Va3StrictHenselianComponentComparison`.

## Va3 Lemma 6.2.3 EP extension over the Galois base (2026-08-24)

- **Exact cited base-change boundary.**
  `Va3FiniteGaloisBase.SourceExtensionData D E` records only a healthy-regular
  test class over the actual finite Galois extension, cartesianness of the
  actual composite source generic square, and the actual healthy-test
  base-change theorem.  These are the precise facts invoked in Va3 3.2.2(4)
  and 3.2.3.3.  Because pinned Mathlib has no abelian schemes, the behavior of
  Vasiu's healthy test class remains deliberately external; the package has no
  component action, descent, open locus, or target-ICM conclusion.
- **Lean deductions.** `sourceModel_extensionProperty` proves that the
  auxiliary source model retains EP over the finite Galois extension, and
  `sourceModel_isICM` proves its full base-changed ICM statement with the
  canonically base-changed generic-fibre isomorphism.
  `SchemeConnectedComponent.connectedSpace` proves that the actual represented
  component carrier is connected.  For each actual Galois element,
  `extendGenericSemilinearMap` applies EP to the actual twisted component
  structure and proves existence and uniqueness of an integral extension of
  every correctly typed generic semilinear morphism; semilinearity is its
  displayed structure-morphism equation.
- **First open source step.** Construct the canonical generic semilinear maps
  on the selected component from `Va3GenericComponentComparison`, use the
  proved EP uniqueness to show their integral extensions preserve that same
  component and satisfy identity/cocycle laws, and then verify Mumford's
  affine-orbit hypothesis.  Only after those deductions should the existing
  `[Mu1, Ch. III, §12, Thm. 1, pp. 111--112]` effectivity boundary be
  applied.

## Prompt-9 hostile audit and roadmap reset (2026-08-14)

- Prompts 2–8 complete the source-role and dependency-architecture inversion.
- Target O remains open: the corrected branches, represented `GL(M)`, Zariski
  closures, SGA3 recovery, global effectivity/descent, and migration away from
  legacy endpoints remain unproved or unconstructed.
- Target M remains open: no actual Shimura-theoretic instance exists.
- Audit and next clusters:
  `POST_ARCHITECTURE_INVERSION_AE3_HOSTILE_AUDIT.md`.
- **Current update (2026-08-15):** the represented finite-free based `GL`
  carrier, its bialgebra-level scalar-extension comparison, and the
  `H0Prime`/`HPrime`-indexed π-contraction are now constructed.  The remaining
  work in this bullet is the source-wide ambient migration and comparison,
  Hopf-closure/flatness/reductivity, the corrected branches, SGA3 recovery,
  global effectivity/descent, and legacy-consumer migration.

## Va3 Lemma 6.2.3 canonical generic Galois component action (2026-08-24)

- **Source object restored.** `Va3FiniteGaloisBase` now carries the actual
  Galois action on the fraction-field cover as well as on the integral
  arithmetic cover, with the proved/displayed compatibility through the
  generic inclusion.  This is the missing actual action needed to type the
  generic descent datum in Va3 line 4712.
- **Component `C` over the target field.**
  `Va3GenericComponentComparison` now retains Vasiu's selected connected
  component of the image over `E(G₂,X₂)` and an actual isomorphism identifying
  its scalar extension with the selected target component over the finite
  Galois field.  The isomorphism is required to be the restriction of the
  canonical map to the scalar-extended ambient Shimura variety.
- **Lean deductions.** `genericBaseChangeAction` constructs the canonical
  Galois action on an actual generic scalar extension.  `targetAction` and
  `coverAction` transport it first through the scalar-extension component
  isomorphism and then through the actual finite Shimura component comparison.
  `targetAction_semilinear` and `coverAction_semilinear` prove the exact
  semilinearity equations.  Identity and cocycle are not fields: they follow
  from the fact that both actions are actual `HeckeAction` group
  homomorphisms.
- **External boundary unchanged in kind.** The component comparison remains
  the narrow Va3 3.2.14--3.2.15 / Deligne `[De1, 1.15]` canonical-Shimura
  component boundary.  Mumford `[Mu1, Ch. III, §12, Thm. 1, pp. 111--112]`
  has not yet been applied or enlarged.
- **First open source step.** Construct the actual generic-fibre
  identification between the selected integral source component
  `C''_p ⊆ E.sourceModel` and `Va3GenericComponentComparison.coverComponent`.
  Transport `coverAction` through it to the generic fibre of `C''_p`, feed
  the resulting maps to `extendGenericSemilinearMap`, prove by connectedness
  and EP uniqueness that the extensions factor through `C''_p` and satisfy
  the action laws, and then verify Mumford's affine-orbit hypothesis.

## Va3 Lemma 6.2.3 source integral component and EP extension (2026-08-24)

- **The missing source object.** `Va3SourceIntegralComponent D E C` is the
  actual `C''_p` of Va3 line 4712: a genuine connected component of the actual
  base-changed source model, an actual ambient generic-fibre identification,
  an actual isomorphism from the component generic fibre to
  `C.coverComponent`, and the equation saying that the component isomorphism
  is the restriction of the ambient one.  It contains no action or descent
  conclusion.
- **Exact narrow boundary.** Because canonical Shimura varieties and the
  prime-to-`p` component action in Va3 3.2.3(1)--(2) are outside pinned
  Mathlib and the concrete project ICM predicate omits that action,
  `Va3Remarks3214And3215ComponentTheorem` now returns this actual source
  component together with its Va3 3.2.14--3.2.15 generic comparison.  This is
  the canonical-Shimura-component boundary at Va3 line 4712; it still returns
  no Galois action, effectivity, target open component, EP transfer, or ICM
  conclusion.  The citation to the closed-embedding comparison remains the
  `Z_(p)` form of Deligne `[De1, 1.15]` used by Va3 3.2.14.
- **Lean deductions.** `twistedGenericFibreIso` constructs the actual
  pullback isomorphism between the twisted and ordinary generic fibres.
  `Va3SourceIntegralComponent.genericAction` transports the already
  constructed canonical Shimura action, and `genericSemilinearMap` converts
  it into the correctly typed map from the twisted generic fibre to the whole
  source-model generic fibre.  `extendedSemilinearMap` is then constructed by
  the proved source EP, and its generic restriction equation is proved.
- **First open source step.** Prove that each `extendedSemilinearMap` factors
  through the selected actual source component.  Then use EP uniqueness to
  prove the identity/cocycle laws for those component endomorphisms and
  establish Mumford's affine-orbit hypothesis before applying `[Mu1, Ch. III,
  §12, Thm. 1, pp. 111--112]`.

## Va3 Lemma 6.2.3 integral component preservation (2026-08-24)

- **Source deduction proved.** At Va3 line 4712, the EP-extended generic
  Galois map preserves the selected component `C''_p`.  Lean now proves this
  rather than storing it: smoothness makes every Galois twist of the nonempty
  component meet the generic fibre; the generic restriction lands in
  `C''_p`; and connectedness of the source together with the clopen image of
  `C''_p` forces the entire integral extension to land there.
- **Actual maps constructed.** `extendedSemilinearMap_range` proves the
  topological range containment.  `componentSemilinearMap` is the resulting
  actual component endomorphism obtained from the open-immersion universal
  property.  `componentSemilinearMap_inclusion` and
  `componentSemilinearMap_over` prove respectively its factorization and
  integral semilinearity, while `componentSemilinearMap_generic` identifies
  its generic fibre with the previously constructed canonical Shimura action.
  The supporting lemmas prove that `Spec Frac(O)` maps to the zero prime and
  that generic-fibre functoriality is an actual pullback square.
- **External boundary unchanged.** The actual source component remains the
  Va3 3.2.14--3.2.15 / Deligne `[De1, 1.15]` canonical-Shimura-component
  boundary.  Mumford `[Mu1, Ch. III, §12, Thm. 1, pp. 111--112]` remains the
  effectivity theorem and has not yet been applied or enlarged.
- **First open source step.** Use EP uniqueness and the already proved generic
  `HeckeAction` laws to prove identity and cocycle for the integral component
  endomorphisms, package the resulting actual component action, and then
  establish Mumford's affine-orbit hypothesis.

## Va3 Lemma 6.2.3 integral Galois component action (2026-08-24)

- **Source deduction proved.** The EP-extended maps on `C''_p` satisfy the
  identity and cocycle laws.  `componentSemilinearMap_twisted_over` gives the
  correctly typed map between Galois twists, and
  `componentSemilinearMap_generic_twisted` identifies its generic fibre with
  the transported canonical Shimura action.  EP uniqueness then proves
  `componentSemilinearMap_one` and `componentSemilinearMap_mul`; neither law is
  a caller field.
- **Actual action constructed.** `componentAut` proves that the map for
  `sigma⁻¹` is the inverse of the map for `sigma`, and `componentAction`
  packages the maps as an actual `FiniteLevel.HeckeAction` over the target
  reflex base.  `componentAction_semilinear` proves the exact base-action
  equation required by `Va3GaloisComponentDescentDatum`.
- **External boundary unchanged.** Component selection remains Va3
  3.2.14--3.2.15 / Deligne `[De1, 1.15]`.  Mumford `[Mu1, Ch. III, §12,
  Thm. 1, pp. 111--112]` remains the actual-object-indexed effectivity theorem
  and has not yet been applied or enlarged.
- **First open source step.** Prove that every orbit of `componentAction` lies
  in an affine open of the actual component, exactly Mumford's hypothesis.
  Then build `Va3GaloisComponentDescentDatum`, apply the existing effectivity
  boundary, and compare the descended component with the target
  normalization.

## Va3 Lemma 6.2.3 affine orbits and effective component descent (2026-08-24)

- **Canonical generic relation.** `BaseChangeCompatibility` records only the
  commuting generic-fibre equation saying that the Va3 3.2.14--3.2.15
  selected component action is the restriction of the canonical Galois
  action on the actual scalar-extended source model.  This remains in the
  same actual-object-indexed canonical-Shimura boundary (the `Z_(p)` form of
  Deligne `[De1, 1.15]`); it contains no affine-orbit or descent conclusion.
- **Lean deductions.** `sourceModelBaseChangeAction` constructs the canonical
  action and proves that it fixes the projection to the unextended source
  model.  EP uniqueness identifies the previously constructed component
  action with its restriction.  The component projection is affine (closed
  immersion followed by an affine arithmetic base-change projection), so the
  inverse image of one affine neighbourhood of the common orbit image proves
  `componentAction_orbit_hasAffineOpen`.  The action, semilinearity, and this
  theorem construct `galoisComponentDescentDatum`; no orbit hypothesis is a
  field of the source theorem.
- **External theorem applied.**
  `Va3MumfordGaloisEffectivityTheorem`, exactly Mumford, *Abelian Varieties*,
  Ch. III, §12, Thm. 1, pp. 111--112 (`[Mu1, p. 112]` in Va3), is applied
  only after its affine-orbit premise is proved.  It produces the actual
  descended component and actual base-change comparison.
- **First open source step.** Compare this descended component with the actual
  target normalization, then derive the strict-henselian connected-component
  isomorphism in the last sentence of Va3 Lemma 6.2.3.

## Va3 Lemma 6.2.3 descended component map to the target ambient model (2026-08-24)

- **Source deduction proved.** The selected Galois-base component maps to the
  actual ambient pullback `M_{O_(v₂)}` through the actual normalization map
  `M₁ → M` and its target-reflex base coordinate.  The constructed integral
  Galois action fixes this morphism: the first coordinate is fixed by EP
  uniqueness and the second by semilinearity over the Galois base action.
- **Effective quotient consumed, not enlarged.**
  `Va3EffectiveGaloisComponentDescent.descendedToAmbient` is constructed from
  the existing categorical quotient universal property.  Its pullback along
  the quotient projection is proved to be the source-component morphism, its
  compatibility with the `O_(v₂)` structure map is proved, and uniqueness is
  derived.  No ambient map, normalization, open component, EP, or ICM
  conclusion was added to the Mumford boundary.
- **External citations unchanged.** Component selection remains Va3
  3.2.14--3.2.15 / Deligne `[De1, 1.15]`; effective quotient existence remains
  Mumford, *Abelian Varieties*, Ch. III, §12, Thm. 1, pp. 111--112.
- **First open source step.** Construct the generic-fibre isomorphism from the
  descended component to `C.targetComponentOverBase`, compatible with
  `descendedToAmbient`; then identify this morphism with the normalization of
  the ambient model in that actual target generic component and hence with an
  open component of the full constructed target normalization.

## Va3 Lemma 6.2.3 descended generic component after Galois extension (2026-08-24)

- **Mathematical statement represented and proved.** Taking generic fibres of
  the actual Mumford descent comparison gives
  `descendedGenericOverExtensionIso`.  Composing it with the selected source
  component identification, the Va3 3.2.14--3.2.15 finite-Shimura component
  comparison, and the scalar-extension identification of the target component
  constructs `descendedTargetGenericComparisonOverExtension`: after extension
  to the actual finite Galois field, the generic fibre of the descended
  component is isomorphic to the scalar extension of Vasiu's selected target
  component.  Its equation over the Galois fraction field is proved.
- **No new external theorem.** The construction consumes only the existing
  actual base-change isomorphism supplied by Mumford effectivity and the
  already isolated canonical-component boundary Va3 3.2.14--3.2.15 (the
  `Z_(p)` analogue of Deligne `[De1, 1.15]`).  Mumford remains exactly
  *Abelian Varieties*, Ch. III, Section 12, Theorem 1, pp. 111--112; neither
  boundary acquires a normalization, open-component, EP, or ICM conclusion.
- **First open source step.** Prove that
  `descendedTargetGenericComparisonOverExtension` respects the two actual
  Galois descent data (equivalently, its fpqc Cech compatibility), and descend
  it to an isomorphism between the generic fibre of the descended component
  and `C.targetComponentOverBase`.  Then prove compatibility with
  `descendedToAmbient` and identify the descended map with the corresponding
  component of the target normalization.

## Va3 Lemma 6.2.3 effective descent of the generic component comparison (2026-08-24)

- **Source-shaped relation represented.** `SourceExtensionData` now records
  that scalar extension along the actual finite Galois generic-base morphism
  is a global fpqc torsor for its actual Galois action.  This is the
  scheme-theoretic double-overlap relation supplied by the finite Galois
  extension in Va3 Lemma 6.2.3, not a component, normalization, EP, or ICM
  conclusion.  The corresponding finite-level categorical quotient is
  derived in `genericScalarExtension_isQuotient`.
- **Lean deduction proved.** The effective component-descent comparison and
  every selected generic-component comparison are proved equivariant.
  Applying the actual quotient universal property separately to the
  comparison and its inverse constructs
  `descendedTargetGenericComparison`, an isomorphism over the target reflex
  fraction field from the generic fibre of the Mumford-descended component
  to `C.targetComponentOverBase`.  Its compatibility with the ambient
  generic Shimura structure morphism is proved in
  `descendedTargetGenericComparison_over`.
- **External citations unchanged.** Component selection/comparison remains
  Va3 3.2.14--3.2.15, the `Z_(p)` form of Deligne `[De1, 1.15]`.
  Effective component quotient existence remains Mumford, *Abelian
  Varieties*, Ch. III, Section 12, Theorem 1, pp. 111--112 (`[Mu1, p. 112]`).
- **First open source step.** Prove that the descended isomorphism is
  compatible with the actual generic fibre of `descendedToAmbient`.  Then
  identify that ambient morphism with the normalization in the selected
  target generic component, obtain the open normalization component, and
  formalize the strict-henselian connected-component comparison used in the
  last sentence of Va3 Lemma 6.2.3.

## Va3 Lemma 6.2.3 descended generic-to-ambient compatibility (2026-08-24)

- **Exact canonical relation retained.** `BaseChangeCompatibility.targetAmbientMap_eq`
  is the commuting generic-fibre equation saying that the actual integral map
  `C''_p → M_{O_(v₂)}` restricts to the canonical finite-Shimura component
  map.  This is part of the existing actual-object-indexed Va3
  3.2.14--3.2.15 component boundary (the `Z_(p)` form of Deligne `[De1,
  1.15]`); it contains no normalization, open component, effective-descent,
  EP, or ICM conclusion.
- **Lean deduction proved.**
  `Va3EffectiveGaloisComponentDescent.descendedTargetGenericComparison_toAmbient`
  proves that the isomorphism from the generic fibre of the Mumford-descended
  component to `C.targetComponentOverBase`, followed by the actual target
  generic morphism, is the generic restriction of `descendedToAmbient`.  The
  proof pulls both maps to the actual finite Galois generic cover and descends
  equality through its proved fpqc quotient universal property.
- **External theorem unchanged.** Effective component existence remains
  exactly Mumford, *Abelian Varieties*, Ch. III, §12, Thm. 1, pp. 111--112
  (`[Mu1, p. 112]` in Va3).  The canonical component comparison remains Va3
  3.2.14--3.2.15 / Deligne `[De1, 1.15]`; neither boundary returns a
  normalization or target integral canonical model.
- **First open source step.** Prove that `descendedToAmbient` realizes the
  normalization of `M_{O_(v₂)}` in the selected actual target generic
  component.  Then identify it with the corresponding open component of the
  full constructed target normalization and derive the strict-henselian
  component comparison in the last sentence of Va3 Lemma 6.2.3.

## Va3 Lemma 6.2.3 / Va3 3.3.2 componentwise extension property (2026-08-26)

- **Narrow standard theorem boundary.**
  `ICMGeometry.NormalFlatGenericClopenExtensionTheorem` says that, for an
  actual healthy regular test `Y` and an actual generic morphism
  `Y_K → ∐ X_i`, the inverse images of the actual coproduct summands extend
  to pairwise disjoint actual opens covering `Y`; each restriction is again a
  healthy regular test and its generic morphism lands in the corresponding
  actual summand.  This is the normal/flat component argument implicit in Va3
  3.2.1--3.2.3 and used after Va3 3.3.2 in Lemma 6.2.3.  It is deliberately
  external because pinned Mathlib has no carrier for regular/normal schemes or
  Vasiu's abelian-scheme definition of healthy regularity.  The standard
  decomposition input is Stacks Project, Tags `033N` and `033M` (normal
  locally noetherian/noetherian schemes are disjoint unions of normal integral
  schemes); flatness excludes vertical components.  The boundary returns no
  extension morphism, EP, component model, or ICM conclusion.
- **Lean deductions proved.** Actual coproduct summands have closed image;
  density extends a generic range factorization through such a summand to the
  whole test scheme.  `exists_extension_sigma_of_normalFlatGenericClopen`
  glues the component EP extensions through the actual coproduct/open-cover
  isomorphism.  `hom_ext_sigma_of_normalFlatGenericClopen` factors two
  candidates through the same actual summands and applies component EP.
  Consequently `hasExtensionProperty_sigma_of_normalFlatGenericClopen`
  proves EP for the actual coproduct, and
  `componentInducedTargetModel_extensionProperty` proves EP for Va3's actual
  component-induced target model using the already derived target
  generic-fibre density.
- **First open source step.** Prove the compact-kernel/ambient-Hecke
  equivariance that maps the component-induced compact quotient model to the
  required open locus of the already constructed target normalization, then
  prove the pro-etale factorization equality.

## Va3 Lemma 6.2.3 finite-adelic compact-kernel quotient factorization (2026-08-26)

- **Narrow canonical-Shimura boundary.**
  `Va3FiniteAdelicMapCompatibility D E C H` records the actual homomorphism
  `G₂(𝔸_f^p) → G(𝔸_f^p)` induced by the already represented finite
  Shimura map, the actual generic Hecke action on the generic fibre of
  `M_{O_(v₂)}`, equivariance of the actual generic Shimura morphism, and the
  inclusion of Va3's chosen compact open `𝒽₀` in the kernel.  This is the
  finite-adelic content of Va3 3.2.3(1), Lemma 3.3.2, and the proof of Lemma
  6.2.3; it contains no quotient morphism, open locus, normalization, EP, or
  ICM conclusion.  The healthy-test restriction used to extend the ambient
  generic action remains exactly the Va3 3.2.2(4)/3.2.3.3 actual-object input
  already exposed by `baseModelOverTargetPrime_extensionProperty`.
- **Lean deductions proved.** The compact kernel fixes the selected generic
  component map.  EP uniqueness promotes this equality to the actual
  Mumford-descended component.  The actual categorical quotient then
  constructs `compactQuotientToAmbient` and all translated quotient maps;
  their coproduct is `componentInducedCompactQuotientToAmbient`.  Lean proves
  `componentInducedCompactQuotient_factorization`: the already constructed
  global pro-etale projection followed by this quotient-to-ambient map is
  exactly `componentInducedToAmbient`.
- **First open source step.** Identify the generic restriction of
  `componentInducedToAmbient` with
  `D.targetGenericToBaseChange D.targetGenericFunctoriality` through
  `componentInducedTargetGenericIso`.  Then use the strict-henselian
  connected-component comparison/local isomorphism in the last sentence of
  Va3 6.2.3 to prove that
  `componentInducedCompactQuotientToAmbient` is an open immersion and hence
  supplies the required open locus.

## Va3 Lemma 6.2.3 component-induced generic compatibility (2026-08-26)

- **Lean deduction proved.** Generic Hecke equivariance is transported through
  the actual generic-fibre projection to the unique integral ambient action in
  `targetGenericToBaseChange_integral_equivariant`.  Checking the resulting
  equation on every actual Hecke-translate summand proves
  `componentInducedTargetGenericIso_toAmbient`: the generic restriction of
  `componentInducedToAmbient`, through `componentInducedTargetGenericIso`, is
  exactly the canonical finite-Shimura morphism
  `D.targetGenericToBaseChange D.targetGenericFunctoriality`.
- **External boundaries unchanged.** The component comparison remains Va3
  3.2.14--3.2.15 / Deligne `[De1, 1.15]`; the finite-adelic action and
  transitivity remain the narrow Va3 3.2.3(1)/3.3.2 canonical-Shimura
  boundary.  No open immersion, normalization, EP, or ICM conclusion was
  added to either boundary.
- **First open source step.** Formalize the actual strict-henselian
  connected-component/local-isomorphism consequence in the last sentence of
  Va3 6.2.3 and use it to prove that
  `componentInducedCompactQuotientToAmbient` is an open immersion.  Its image
  then supplies the required open locus of the constructed target
  normalization.

## Va3 Lemma 6.2.3 strict-henselian componentwise open locus (2026-08-26)

- **Exact component boundary.**
  `Va3StrictHenselianCompactQuotientComponentComparison` is indexed by the
  actual common strict henselization and the already constructed actual
  compact-quotient-to-ambient morphism.  It supplies genuine represented
  source and target connected components, actual isomorphisms along that
  morphism, a cover of the source by those components, and disjointness of
  the target components.  It does not require the target components to cover
  the ambient model: their union is the open locus to be derived.  It contains
  no open-immersion, normalization, EP, or ICM conclusion.
- **External citations retained narrowly.** The local reflex-prime map remains
  `[Mi3, 4.7]`, exactly as cited in Va3 Lemma 6.2.3.  Existence, faithful
  flatness, and the standard base-change properties of the common strict
  henselization remain EGA IV, Section 18.8.  Identification of the canonical
  Shimura components remains Va3 Remarks 3.2.14--3.2.15, the
  `Z_(p)` form of Deligne `[De1, 1.15]`.  None of these boundaries returns the
  desired ambient open immersion.
- **Lean deductions proved.** The compact-quotient map is proved to lie over
  `Spec O_(v₂)`.  On the common strict henselization, componentwise
  isomorphisms plus source coverage and target-component disjointness prove
  that its scalar extension is an open immersion.  Faithfully flat descent of
  open immersions then proves
  `componentInducedCompactQuotientToAmbient_isOpenImmersion` for the original
  actual morphism.
- **First open source step.** Assemble the canonical comparison above from the
  existing Va3 3.2.14--3.2.15 component data, then identify the full target
  normalization with the component-induced target model.  Composing that
  identification with the already pro-etale compact-quotient projection gives
  the required factorization through the newly proved ambient open locus.

## Va3 Lemma 6.2.3 finite-Galois factor in the strict henselization (2026-08-26)

- **Source-faithful carrier correction.** The strict-henselian comparison is
  now indexed by its own family of actual strict-henselian connected
  components.  It is not indexed by generic Hecke-orbit components: scalar
  extension can split a generic connected component, and Va3's last sentence
  compares the resulting connected components themselves.
- **Smallest missing actual object.**
  `Va3FiniteGaloisBase.StrictHenselizationFactorization` records the chosen
  local factor of the finite etale Galois reflex extension inside the common
  strict henselization, as an actual arithmetic-base map with the exact
  integral and generic triangle equations.  It has no component, open-locus,
  normalization, EP, or ICM conclusion.
- **Lean deduction proved.** The two source-base triangle equations follow,
  and pullback pasting constructs `sourceModelIso`: further base change of the
  actual finite-Galois source model through the chosen factor is canonically
  the direct base change of the source model to the common strict
  henselization.  Both projection and structure-morphism equations are proved.
- **External citations unchanged.** Etaleness of the local reflex-prime map
  remains `[Mi3, 4.7]`; existence/local-factor behavior of strict
  henselization remains EGA IV, Section 18.8; canonical Shimura-component
  comparison remains Va3 3.2.14--3.2.15 / Deligne `[De1, 1.15]`.
- **First open source step.** Base change the selected finite-Galois source
  component and the Mumford descent comparison along the new actual factor,
  represent the connected components which occur after this scalar extension,
  and assemble the corrected strict-henselian comparison family along the
  compact-quotient-to-ambient morphism.

## Va3 Lemma 6.2.3 strict-base change of the descended component (2026-08-26)

- **Actual objects constructed.** `sourceComponentOverStrict` is the scalar
  extension of Vasiu's selected finite-Galois component `C''_p` through the
  chosen local factor.  Its canonical map to the direct strict-base change of
  the source model is constructed using `sourceModelIso` and proved both open
  and closed.  `descendedComponentOverStrict` and
  `descendedComponentIteratedOverStrict` are the direct and iterated scalar
  extensions of Mumford's descended component.
- **Lean deductions proved.** `ICMBaseChange.baseChangeIso` transports an
  actual isomorphism over a base through any actual arithmetic base change.
  Horizontal pullback pasting constructs `descendedComponentPastingIso`, and
  its composite with the scalar extension of `Q.baseChangeIso` gives
  `descendedComponentOverStrictIsoSourceComponent`.  Lean proves this
  isomorphism is over the common strict base and that its old-scheme
  projection is exactly the actual Mumford quotient projection.
- **External citations unchanged.** `[Mi3, 4.7]` remains the boundary for
  local reflex-prime etaleness; EGA IV, Section 18.8 for the common strict
  henselization and its finite-etale local factor; Mumford `[Mu1, Ch. III,
  Section 12, Thm. 1]` for effective Galois descent; and Va3
  3.2.14--3.2.15 / Deligne `[De1, 1.15]` for canonical Shimura-component
  comparison.  No connectedness after scalar extension, ambient open locus,
  normalization, EP, or ICM conclusion is assumed here.
- **First open source step.** Represent the independent family of actual
  connected components covering `sourceComponentOverStrict` (scalar
  extension can split it), transport that family through the proved strict
  comparison and the compact quotient, and assemble
  `Va3StrictHenselianCompactQuotientComponentComparison` along the actual
  quotient-to-ambient morphism.

## Va3 Lemma 6.2.3 strict-component representability prerequisite (2026-08-26)

- **A/B/C classification.** The final strict-henselian component comparison
  is Rule **A**: Va3 Lemma 6.2.3, lines 4709--4714, calls it the last part of
  the lemma, with the actual component identification supplied by Va3
  3.2.14--3.2.15.  The newly exposed prerequisite that the common strict
  henselization is Noetherian is Rule **B**, not a transfer conclusion.
- **Smallest typed B_SRC statement.** `Va3CommonStrictHenselization.noetherian`
  says only `IsNoetherianRing carrier` for the already represented common
  strict henselization.  The exact standard citation is Stacks Project,
  Tag `07QL`, Lemma 15.46.3: a local ring is Noetherian iff its strict
  henselization is Noetherian.  It supplies no component, comparison,
  quotient, open immersion, normalization, EP, or ICM conclusion.
- **Probe theorem proved.** `/private/tmp/Va3StrictComponentProbe2.lean`
  formalizes Stacks Tag `04MF` in the needed direction: a Noetherian
  topological space is locally connected, hence a locally Noetherian scheme
  is locally connected.  It then constructs an actual
  `SchemeConnectedComponent` by restricting to the open topological
  connected component and proves that the family indexed by topological
  `ConnectedComponents` covers the scheme with pairwise disjoint ranges.
- **Check passed.** Direct `lake env lean` passed on the probe and on
  `CorrectedPreabelianTransferSourceData.lean`; the latter reported only its
  pre-existing linter warnings and the standard `propext`,
  `Classical.choice`, and `Quot.sound` axiom prints.
- **First open source step.** After the focused dependency `.olean` is
  refreshed, move the passing generic lemmas into
  `Va3ComponentNormalization.lean`, instantiate the represented family on
  `sourceComponentOverStrict`, and transport it through the proved strict
  comparison and compact quotient to assemble
  `Va3StrictHenselianCompactQuotientComponentComparison`.

## Va3 Lemma 6.2.3 represented strict-source component family (2026-08-26)

- **A/B/C classification retained.** The final strict-henselian component
  comparison remains Rule **A**: Va3 Lemma 6.2.3, lines 4709--4714, whose last
  sentence calls the connected-component assertion trivial.  The only new
  standard input remains the already recorded Rule **B** statement that the
  common strict henselization is Noetherian (Stacks Project Tag `07QL`).  The
  passage from Noetherianity to locally connected represented components is
  an internal Lean deduction following Tag `04MF`; no Rule **C** gap was
  introduced.
- **Lean deductions proved.** `ICMGeometry` now proves that a Noetherian
  topological space is locally connected, that a locally Noetherian scheme is
  locally connected, and that its actual topological connected components
  are represented by open-and-closed subschemes forming a covering pairwise-
  disjoint family.  Represented components and covering families can be
  transported through actual scheme isomorphisms.
  `sourceComponentOverStrict_isLocallyNoetherian` derives local
  Noetherianity from smooth base change over the Noetherian strict base.
  Consequently `sourceComponentOverStrictComponents` is the required actual
  represented family covering `sourceComponentOverStrict`, and
  `descendedComponentOverStrictComponents` transports that family through
  `descendedComponentOverStrictIsoSourceComponent`; the transported family
  covers the strict base change of Mumford's descended component.
- **Focused checks passed.** `/private/tmp/Va3StrictFamilyProbe.lean` and a
  direct `lake env lean` check of
  `RequestProject/Conditional/Va3ComponentNormalization.lean` both pass.  The
  focused module reports only `propext`, `Classical.choice`, and `Quot.sound`
  for its printed strict-comparison consequences.
- **First open source step.** Formalize the compact-level canonical Shimura
  component relation used by Va3 Remark 3.2.15 and the last sentence of Lemma
  6.2.3: transport the represented descended-component family through the
  actual compact quotient, identify the resulting quotient components with
  actual components of the strict-base-changed ambient model, and assemble
  `Va3StrictHenselianCompactQuotientComponentComparison`.  An arbitrary
  pro-etale quotient does not supply these component isomorphisms, so this
  step must consume the existing actual 3.2.14--3.2.15 canonical-Shimura
  component source data and must not add a conclusion-shaped comparison
  field.

## Va3 Lemma 6.2.3 represented compact-level strict components (2026-08-26)

- **Source-order correction.** Va3 Remark 3.2.15 states its compact-level
  open-and-closed conclusion for two integral canonical models which already
  exist, and Lemma 6.2.3 calls the strict connected-component comparison
  trivial only after proving existence.  It therefore cannot be used as an
  oracle to prove the target ICM/open locus without creating a circular
  dependency.  The active Rule-A step remains the component relation itself;
  no open-immersion or final comparison field was added.
- **Lean deductions proved.** The actual component-induced compact quotient
  is smooth over the target reflex ring.  Its base change to the Noetherian
  common strict henselization is consequently locally Noetherian and locally
  connected.  `compactQuotientModelOverStrictComponents` therefore gives the
  genuine represented connected components of that actual compact-level
  model, and the cover and pairwise-disjointness theorems are derived from
  the quotient type of actual topological connected components.
- **A/B/C classification.** This is an internal Lean consequence of
  smoothness and the already recorded narrow Rule-B source input that the
  common strict henselization is Noetherian (Stacks Tag `07QL`).  It adds no
  Rule-B or Rule-C boundary.  The remaining canonical component assignment
  is Rule A, supported by Va3 3.2.14--3.2.15 and Lemma 6.2.3, lines
  4709--4714.
- **First open source step.** Construct the represented components of the
  strict-base-changed ambient model, then identify, along the actual
  compact-quotient-to-ambient morphism, the ambient component corresponding
  to each actual compact-level source component.  Assemble the existing
  `Va3StrictHenselianCompactQuotientComponentComparison` from those derived
  families; do not infer component isomorphisms from pro-etaleness and do not
  assume the final open immersion.

## Va3 Lemma 6.2.3 represented ambient strict components (2026-08-26)

- **Exact source order.** Va3 Lemma 6.2.3, lines 4709--4714, constructs the
  target in the reverse direction before its last strict-henselian component
  comparison.  Va3 Remark 3.2.15, lines 2013--2015, states its compact-level
  open-and-closed conclusion only when both integral canonical models already
  exist, so that conclusion is not used as an oracle here.
- **Lean deductions proved.** `ambientModelOverStrict` is the actual scalar
  extension of `D.baseModelOverTargetPrime` to the common strict
  henselization.  Its already proved smoothness over the Noetherian strict
  base gives `ambientModelOverStrict_isLocallyNoetherian` and
  `ambientModelOverStrict_locallyConnectedSpace`.  The family
  `ambientModelOverStrictComponents` therefore represents its genuine
  topological connected components, and the cover and pairwise-disjointness
  theorems are derived internally.
- **A/B/C classification.** No new dependency was introduced.  This is an
  internal Lean consequence using the already recorded narrow Rule-B input
  `Va3CommonStrictHenselization.noetherian` (Stacks Project Tag `07QL`).  The
  remaining component identification along the actual compact-quotient map
  is Rule A: Va3 Lemma 6.2.3, lines 4712--4714, together with the generic
  canonical component identification of Va3 3.2.14--3.2.15.
- **First open source step.** Formalize the Rule-A restriction of the actual
  strict compact-quotient map to the represented source and ambient component
  families, proving the component isomorphisms and injectivity of the induced
  component assignment.  Then assemble
  `Va3StrictHenselianCompactQuotientComponentComparison`; do not add a
  conclusion-shaped field asserting that comparison or the resulting open
  immersion.

## Va3 3.2.14 compact-level generic closed embedding (2026-08-26)

- **A/B/C classification.** The effective compact-kernel generic embedding is
  Rule **B**: Va3 Remark 3.2.14 states the closed-embedding theorem and says
  that its proof is the `Z_(p)` variant of Deligne `[De1, 1.15]`, starting
  from Va3 3.3.1.  Equality of the derived groups makes the image a union of
  connected components.  The eventual integral strict-component comparison
  remains Rule **A**, the last sentence of Va3 Lemma 6.2.3.  No Rule **C**
  source gap is introduced here.
- **Smallest actual-object source boundary.** The new
  `Va3CompactLevelGenericClosedEmbedding` is indexed by the already
  constructed categorical compact quotient and the already constructed map
  `componentInducedCompactQuotientToAmbient`.  It says only that the generic
  fibre of that map is both an open immersion and a closed immersion.  This
  is the effective-kernel content missing from the weaker relation
  `compactOpen_mem_ker : H₀ ⊆ ker`.  It contains no integral component
  isomorphism, strict-henselian comparison, ambient open immersion,
  normalization, extension-property, or target-ICM conclusion.
- **Lean deductions proved.** For an arbitrary open-and-closed immersion of
  locally connected schemes,
  `representedConnectedComponentsMap_isIso_of_open_closed` proves that every
  canonical restriction to represented connected components is an
  isomorphism.  `representedConnectedComponents_map_range_eq_of_open_closed`
  identifies its component image, and
  `mappedConnectedComponentIndex_injective_of_open_closed` proves injectivity
  on actual topological connected-component classes.  These are internal
  topological/scheme-theoretic consequences, not source fields.
- **First open source step.** Transport the new generic component facts
  through the common strict henselization and prove the corresponding
  integral restrictions
  `strictHenselianCompactQuotientComponentMap` are isomorphisms and that
  `strictHenselianCompactQuotientComponentIndexMap` is injective.  Then feed
  those theorems to
  `strictHenselianCompactQuotientComponentComparison_of_maps`.

## Va3 pro-finite compact quotient and global normalization (2026-08-26)

- **Exact source clause.** Va3 2.9 warns that the infinite-level morphism is
  not finite but is *pro-finite*.  Va3 3.2.2(1) and the discussion used in
  3.2.14 describe the source as a projective limit of finite-level etale
  quotients.  Therefore the actual projection from the infinite-level
  component to its compact-open quotient is integral.
- **Smallest source-shaped boundary.** `Va3CompactQuotientProFinite` is indexed
  by the already constructed actual categorical compact quotient and states
  only `IsIntegralHom R.quotient.proj`.  The current generic
  `VasiuProEtaleCoverData` retains an etale tower and its limit but does not
  retain finiteness of its levels, so integrality cannot be recovered from
  that carrier alone.  The new clause contains no ambient morphism,
  normalization comparison, extension property, pro-etale conclusion, or
  integral-canonical-model conclusion.
- **Lean deductions proved.** Integrality passes through the explicit
  component-induced pullback projection.  Composing with the already proved
  Va3 3.2.15 closed immersion proves
  `componentInducedToAmbient_integral` without the invalid assertion that an
  arbitrary infinite coproduct of integral component maps is integral.
  Smoothness makes the global component-induced model normal in its full
  target generic fibre.  Relative-normalization universality then constructs
  `targetNormalizationToComponentInduced`, proves it is an isomorphism, and
  packages `targetNormalizationComponentInducedIso`.  Thus the globally
  induced model is identified with the actual target normalization constructed
  before the transfer theorem.
- **A/B/C classification.** The pro-finite assertion is Rule **A**, stated by
  Va3 and retained narrowly because the present generic tower carrier omits
  its finite-level clause.  All normalization and integrality consequences
  are internal Lean deductions.  No Rule C source gap or conclusion-shaped
  transfer oracle was introduced.
- **First open source step.** After refreshing the focused
  `Va3ComponentNormalization` `.olean`, transport the already proved global
  ICM witness and the component-induced pro-etale compact-quotient projection
  across `targetNormalizationComponentInducedIso`.  This closes the target
  normalization's full ICM and pro-etale/finite-level quotient structures
  before assembling the general Va3 6.2.3 transfer theorem.

## R1C represented modular adjoint reductivity (2026-08-26)

- **Exact source clause.** SGA 3, Expose XXII, Corollaire 4.3.2: if `G` is a
  reductive group scheme and `Q` is an invariant subgroup of multiplicative
  type, then `Q` is central, `G/Q` is representable by a reductive group
  scheme, and the quotient morphism is etale-locally split.  In the present
  split `GL2` specialization this supplies reductivity of the represented
  quotient by the scalar centre.
- **Actual objects indexed.** `GL2Adjoint.SGA3AdjointQuotientReductivity` is
  specialized to the constructed `GL2Adjoint.centre`, represented
  scheme-theoretic image `GL2Adjoint.pgl2`, and actual quotient morphism
  `GL2Adjoint.adjointQuotient`.  It contains no Shimura datum, reflex field,
  canonical model, integral model, or transfer conclusion.
- **Constructed premises.** `GL2SplitReductive.isReductive` supplies the
  nonempty-root split reductive source, while
  `GL2Adjoint.adjointCentralQuotient` combines the proved kernel/centre and
  schematic-dominance presentation with the separately recorded narrow fppf
  quotient theorem.
- **Lean consumer.** `GL2Adjoint.pgl2_isReductive` consumes exactly those
  premises, and `ModularCurveShimura.adjointGroup_isReductive` exposes the
  resulting theorem at the actual adjoint group.  Its conclusion is the exact
  type of `CorrectedGoodHodgeCoverSourceData.adjointReductive` for the modular
  candidate.
- **A/B/C classification.** Rule **B**, `B_SRC`: the quotient theorem is a
  classical SGA 3 input at actual constructed objects.  The public generic
  carrier field is not yet removed, so this entry records an advanced supplier
  rather than claiming a retired dependency.

## R1C adjoint reductivity from the integral generic fibre (2026-08-26)

- **Exact source clause.** SGA 3, Exposé XIX, Definition 2.7: reductivity is
  stable under arbitrary base change.  Here it is applied only to the rational
  generic fibre of the actual reductive `ℤ_(p)`-model already carried by
  `IntegralModelAtP`.
- **Actual objects indexed.** The retained field
  `adjointIntegralModel_genericFibreReductive` has type
  `IsReductive (adjointIntegralModel.model.baseChange ℚ)`.  It is indexed by
  the carried integral model and contains no Shimura-pair, canonical-model,
  normalization, pro-etale, ICM, or transfer conclusion.
- **Lean deduction.** The former field
  `CorrectedGoodHodgeCoverSourceData.adjointReductive` has been removed.
  A theorem with that name now transports generic-fibre reductivity through
  the already carried actual isomorphism
  `adjointIntegralModel.genericFibreComparison : model_ℚ → adjointGroup`,
  using `AffineGroupHopf.IsReductive.of_isIsomorphism`.
- **A/B/C classification.** Rule **B**, `B_SRC`.  The caller-selected
  reductivity of the downstream adjoint group is retired and replaced by the
  strictly semantically prior, actual-model-indexed base-change theorem.

## R1C adjoint datum constructed from the cover datum (2026-08-26)

- **Removed public choice.** `CorrectedGoodHodgeCoverSourceData` no longer
  carries an independently selected `adjointDatum` followed by the equality
  `S.adjointDatum coverDatum = adjointDatum`.
- **Construction.** Its adjoint datum is definitionally
  `S.adjointDatum coverDatum`. The Shimura-pair and adjoint-abelian-type
  predicates, the datum map, the realization-indexed derived isogenies, and
  the reflex-field compatibility are all indexed directly by this value.
  The old projection-style API remains only as an abbreviation and an `rfl`
  theorem, so downstream statements need no conclusion-shaped wrapper.
- **A/B/C classification.** Internal definitional construction; no source
  theorem and no new boundary. This strictly retires the extra caller choice
  while leaving the ambient `ShimuraDatumBoundary.adjointDatum` operation as
  an explicit remaining R1B semantic dependency.

## R1B literal modular semantics on the Target-M residual carrier (2026-08-26)

- **Actual definitions constructed.**
  `ModularCurveLiteralSemantics.boundary` fixes the datum type to the concrete
  modular cover/adjoint alternatives.  Its `IsShimuraPair` clauses use the
  represented `GL₂` and `PGL₂`, the actual Deligne morphism, the literal
  rank-two SV1/SV2/SV3 predicates, the nonzero symplectic polarization, the
  represented adjoint quotient and its Hodge-factorization equation.  Its
  `MapsDatum`, `adjointDatum`, and `reflexField` operations are definitions;
  the latter is the already computed Galois-stabilizer field `ℚ`.
- **Separating witness.** `trivialH_fails_literal_axioms` proves that replacing
  the constructed Hodge morphism by the trivial morphism violates SV2.
- **Direct production consumer.**
  `ModularCurveLiteralSemantics.targetMResidualBoundary` fills
  `TargetMResidualBoundary.shimuraDatum` with that fixed construction and asks
  its caller only for the still-open good-embedding boundary.  Thus the
  modular specialization no longer asks the Target-M caller to choose the
  Shimura semantic vocabulary.
- **A/B/C classification.** No new source theorem.  The only external inputs
  occurring in the adjoint truth theorem remain the already recorded narrow
  actual-object SGA 3 quotient inputs.  The literal bridge and residual-carrier
  specialization are internal constructions.  This does not construct the
  R1D canonical model or the remaining R1E/M1 fields.

## R1E cover reflex-field equality derived from the toric inclusion (2026-08-26)

- **Named dependency retired.** `CorrectedPreabelianTransferData` no longer
  asks its caller to assert
  `E(G₁,X₁) = E(G,X)`.  It asks only for the semantically prior inclusion
  `E(Res_{K/ℚ} 𝔾_m,h_T) ⊆ E(G,X)`.
- **Exact source relation consumed.** Vasiu Theorem 6.5.1.1(c) identifies the
  cover reflex field as the compositum
  `E(G₁,X₁) = E(G,X) · E(Res_{K/ℚ} 𝔾_m,h_T)`.  The transfer setup
  then uses the equality of the cover and base reflex fields, as in the
  preamble of GST §8.2 and Va3 Lemma 6.2.3.
- **Lean deduction.** `CorrectedPreabelianTransferData.coverReflexField_eq`
  rewrites the carried compositum theorem and applies `sup_eq_left` to the new
  toric inclusion.  The existing prime transport and
  `gst_8_2_4_preabelian_transfer` consume this derived theorem unchanged.
- **A/B/C classification.** No new source theorem is introduced.  This is an
  internal deduction from the already recorded Rule-B/source-shaped
  compositum statement plus a strictly weaker actual-subfield input.  For the
  literal modular boundary both reflex-field operations are already computed
  as `ℚ`, so the new input is constructible by reflexivity on the intended M1
  candidate.

## R1E modular good-Hodge-cover semantic constructor (2026-08-26)

- **Named dependency retired.** The modular specialization no longer asks a
  caller to choose the cover group or datum, adjoint group or datum, Shimura
  and Hodge-type predicates, quotient morphism, scalar centre, central
  quotient proof, or reflex-field compatibility when constructing
  `CorrectedGoodHodgeCoverSourceData`.
- **Lean construction.**
  `ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData` fixes those
  fields from the actual represented `GL₂`, represented `PGL₂`, constructed
  adjoint quotient and Hodge factorization, literal SV predicates, and the
  computed rational reflex field.
- **Remaining source cone.** The constructor retains only the later
  Weil-restriction realization, Va3 6.5.1.1(b) derived-isogeny family,
  good-lattice/embedding inputs, actual integral models with the narrow SGA 3
  generic-fibre reductivity clause, and actual level compatibility. It supplies
  neither a canonical Shimura model nor an honest target distinct from the
  cover.
- **A/B/C classification.** Internal construction consuming only previously
  recorded actual-object SGA 3 quotient inputs; no new B_SRC or source gap.

## R1E modular identity Weil-restriction construction (2026-08-26)

- **Actual mathematical construction.** For the modular specialization take
  `F = ℚ` and `Gˢ = PGL₂`. Restriction of scalars along the identity
  extension is canonically the same represented affine group. The defining
  adjunction on actual point groups is induced by the algebra equivalence
  `ℚ ⊗[ℚ] B ≃ₐ[ℚ] B`.
- **Lean construction.** `IsWeilRestrictionOf.identity` transports actual
  `PGL₂`-points through the tensor-product left unitor and proves the group
  equivalence. The modular `correctedGoodHodgeCoverSourceData` source text now
  fixes `TotallyRealUnramifiedField.rat hp`, the represented adjoint group, and
  this identity-restriction witness internally rather than accepting those
  three objects from its caller.
- **A/B/C classification.** Internal construction; no classical source input,
  semantic oracle, canonical-model claim, or transfer conclusion.
- **Verification status.** The scratch construction, the changed source
  module, and the direct importing modular consumer all pass focused Lean
  checking against the refreshed `CorrectedHodgeCoverSourceData.olean`.
  Therefore the named dependency
  `caller_modular_weil_restriction_semantics` is retired: the modular caller
  no longer supplies the totally real field, the simple adjoint group over it,
  or the Weil-restriction witness.

## R1E modular derived subgroup construction (2026-08-26)

- **Actual mathematical construction.** The determinant character of the
  represented modular `GL₂` is constructed as a bialgebra map
  `ℚ[T,T⁻¹] → O(GL₂)` sending `T` to the universal determinant. Counit and
  comultiplication compatibility are proved from the actual matrix Hopf
  formulas.
- **Lean construction.** `ModularCurveDerived.specialLinear` is the
  scheme-theoretic kernel of that determinant morphism and hence an actual
  represented closed subgroup of the fixed modular cover. Its pointwise
  kernel characterization follows from the general represented-kernel theorem.
  The modular good-cover constructor now fixes this subgroup internally and
  types the remaining Va3 6.5.1.1(b) derived-isogeny input over it.
- **A/B/C classification.** Internal construction; no classical source input,
  semantic oracle, canonical-model claim, or transfer conclusion.
- **Verification status.** The scratch proof, focused production source, and
  direct importing consumer all pass after the focused `.olean` refresh.
  Therefore `caller_modular_cover_derived` is retired: the modular caller no
  longer chooses the derived closed subgroup of the fixed cover `GL₂`.

## R1E modular standard good-lattice construction (2026-08-26)

- **Actual mathematical construction.** Every invertible two-by-two rational
  matrix scales the standard alternating form on `ℚ²` by its determinant.
  Hence the represented modular `GL₂(ℚ)` acts faithfully through the actual
  similitude group `GSp(ℚ²,ψ)`. The `ℤ_(p)`-span of the two standard basis
  vectors is finitely generated and spans the rational plane.
- **Lean construction.** `ModularCurveGoodLattice.context` packages the
  nonzero perfect alternating plane, the faithful determinant-similitude
  representation, and the standard lattice as an actual
  `GoodLatticeSourceContext`. The modular good-cover constructor is indexed by
  this fixed context rather than accepting a caller-selected one.
- **A/B/C classification.** Internal linear algebra and lattice mathematics;
  no classical source input, semantic oracle, canonical-model claim, or
  transfer conclusion is introduced. The two later Vasiu goodness predicates
  remain explicit inputs at the constructed context.
- **Verification status.** The scratch proof, focused production source, and
  direct importing modular consumer all pass after the focused `.olean`
  refresh. Therefore `caller_modular_good_lattice_context` is retired: the
  modular caller no longer chooses the symplectic space, faithful
  similitude representation, or lattice; only the two later Vasiu goodness
  propositions remain explicit at the constructed context.

## R1E modular good-lattice predicate weakened (2026-08-27)

- **Named dependency retired.** The modular good-cover constructor no longer
  asks for the full proposition
  `IsGoodLatticeWithRespectTo (ModularCurveGoodLattice.context p hp)`.
  Its perfect-form clause is supplied internally, leaving only the actual-
  context assertion `IsReductiveZariskiClosureWithRespectTo` as an input.
- **Lean construction.** `ModularCurveGoodLattice.lattice_inducesPerfectForm`
  uses the explicit integral basis of the standard `Z_(p)`-lattice, the
  coordinate pullback of the standard alternating form, and its rational
  comparison to prove condition (1) of Vasiu Section 5.8.3. The direct
  consumer `ModularCurveLiteralSemantics.correctedGoodHodgeCoverSourceData`
  combines this theorem with the remaining reductive-closure clause.
- **A/B/C classification.** Internal rank-two integral linear algebra; no
  source theorem, semantic oracle, canonical-model claim, or transfer
  conclusion is introduced.
- **Verification status.** The focused dependency build and the direct
  focused consumer check both pass. Therefore
  `caller_modular_good_lattice_proposition` is retired and replaced by the
  strictly weaker `caller_modular_reductive_zariski_closure` dependency.

## R1E modular good embedding derived from the good lattice (2026-08-27)

- **Exact source clause.** Va3 Corollary 5.8.6 (source lines 4505--4511): if
  `p ≥ max(5, dim_Q(W) / 2)` and there is a `Z_(p)`-lattice good with respect
  to `f`, then `f` is a good embedding with respect to `p`.
- **Narrow source boundary.** `ModularCurveLiteralSemantics.VasiuCorollary586`
  states that implication uniformly at an actual `GoodLatticeSourceContext`.
  It does not contain a chosen lattice, reductive-closure witness, integral
  model, canonical model, or transfer conclusion.
- **Lean deduction and direct consumer.** On
  `ModularCurveGoodLattice.context p hp`, the symplectic space is the actual
  plane `Fin 2 -> Q`, so the numerical bound reduces to the already carried
  `5 ≤ p`. The theorem
  `goodEmbeddingAtP_of_reductiveZariskiClosure` combines the constructed
  perfect-form clause with the remaining reductive-closure premise and applies
  Corollary 5.8.6. The modular
  `correctedGoodHodgeCoverSourceData` constructor now derives its
  `goodEmbeddingAtP` field and no longer accepts that proposition separately.
- **A/B/C classification.** Rule **B**, `B_SRC`: the retained input is the
  exact source implication, semantically prior to the modular instance. Thus
  `caller_modular_good_embedding_proposition` is retired; the actual modular
  reductive Zariski-closure assertion remains open.

## R1E standard modular cover integral model (2026-08-27)

- **Exact source clause.** SGA 3, Exposé XXII §1.13 and Exposé XXIII
  §3.5 give the split root-subgroup description and generators-and-relations
  presentation used here for the classical assertion that standard `GL₂` is
  reductive over an arbitrary base.  It is applied only to the actual object
  `GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp)`.
- **Narrow source boundary.** `SGA3StandardGL2Reductivity p hp` is exactly the
  reductivity of that represented `GL₂/ℤ_(p)`.  It contains no chosen model,
  generic-fibre comparison, Shimura variety, level, or transfer conclusion.
- **Lean construction and direct consumer.** `standardCoverIntegralModel`
  fixes the integral group to represented `GL₂/ℤ_(p)` and uses the proved
  `coordinateBaseChangeBialgEquiv` to identify its rational generic fibre with
  the modular `GL₂/ℚ`.  The modular
  `correctedGoodHodgeCoverSourceData` constructor now fills
  `coverIntegralModel` internally and its level-compatibility premise is typed
  against this constructed model.
- **A/B/C classification.** Rule **B**, `B_SRC`.  The named dependency
  `caller_modular_cover_integral_model` is retired and replaced by the smaller
  semantically prior reductivity theorem on the fixed standard integral
  group.  The reductive Zariski-closure predicate, adjoint integral model, and
  later R1D/M1 data remain open.

## R1E standard modular adjoint integral model (2026-08-27)

- **Exact source clause.** SGA 3, Exposé XXII, Corollaire 4.3.2 gives
  representability and reductivity of the quotient of a reductive group
  scheme by its central subgroup of multiplicative type, compatibly with base
  change. Applied to the scalar centre of split `GL₂/ℤ_(p)`, its rational
  generic fibre is the represented quotient `GL2Adjoint.pgl2` already fixed on
  the modular path.
- **Narrow source boundary.** `SGA3StandardPGL2IntegralModelExistence p hp`
  asserts only existence of an `IntegralModelAtP` of the fixed represented
  modular adjoint group whose rational generic fibre is reductive. It contains
  no caller-selected Shimura datum, Shimura variety, level, canonical model,
  or transfer conclusion.
- **Lean construction and direct consumer.** `standardAdjointIntegralModel`
  chooses the actual model internally from that classical existence theorem,
  and `standardAdjointIntegralModel_genericFibreReductive` extracts its
  source-supplied generic-fibre consequence. The modular
  `correctedGoodHodgeCoverSourceData` constructor now fills both corresponding
  fields internally; only the actual subgroup containment for the resulting
  fixed hyperspecial levels remains as its level input.
- **A/B/C classification.** Rule **B**, `B_SRC`. The named dependency
  `caller_modular_adjoint_integral_model` is retired and replaced by the
  smaller semantically prior actual-object existence theorem. R1D and the
  downstream honest-target integral/model fields remain open.

## R1C integral modular adjoint quotient and level functoriality (2026-08-27)

- **Exact source clause.** SGA 3, Exposé XXII, Corollaire 4.3.2 constructs the
  reductive quotient of a reductive group scheme by a central subgroup of
  multiplicative type, compatibly with base change. Applied over `ℤ_(p)` to
  the scalar centre of standard `GL₂`, this supplies the standard integral
  `PGL₂` and an integral quotient whose rational generic fibre is the already
  represented `GL2Adjoint.adjointQuotient`.
- **Narrow source boundary.** `SGA3StandardPGL2IntegralQuotientExistence`
  contains the actual adjoint integral model, the actual integral quotient
  morphism, its generic-fibre commuting square, and generic-fibre reductivity.
  It contains no hyperspecial-level assertion, Shimura variety, canonical
  model, or transfer conclusion.
- **Lean deduction and direct consumer.** The general theorem
  `IntegralModelAtP.map_hyperspecialLevel_le` proves that any such integral
  morphism carries integral points, hence the associated hyperspecial level,
  into the target level. `standardLevelCompatibility` applies it to the
  modular quotient. The modular good-cover constructor no longer asks for
  level containment, and its focused direct elaboration passes against the
  refreshed dependency.
- **A/B/C classification.** Rule **B**, `B_SRC`. This strictly replaces the
  downstream caller assertion by the semantically prior actual integral
  quotient. The named dependency `caller_modular_level_compatibility` is
  retired from the actual modular good-cover path.

## R1C actual modular adjoint semantic carrier (2026-08-27)

- **Construction.** `ActualShimuraDatum` contains only one represented group,
  one datum, and the literal Shimura/adjoint-abelian-type proofs. The later
  good-Hodge-cover group, cover datum, derived subgroup, and Va3 6.5.1.1(b)
  isogeny family remain in `CorrectedGoodHodgeCoverSourceData`.
- **Actual objects indexed.** `ModularCurveLiteralSemantics.actualAdjointDatum`
  uses represented `PGL₂`, the constructed `GL₂ → PGL₂` quotient, literal
  SV1/SV2/SV3, and the computed rational reflex-field operation.
  `targetMResidualBoundary` consumes this actual value directly.
- **Named dependency retired.** The modular actual datum no longer requires a
  good-Hodge-cover package merely to exist. The focused direct-consumer check
  passes against the refreshed carrier, retiring
  `good_cover_prerequisite_for_actual_datum` from the Target-M residual path.
- **A/B/C classification.** Internal carrier correction and semantic
  construction. No new B_SRC theorem, model-existence input, or transfer
  conclusion is introduced.

## R1E modular universal derived isogenies selected from source existence (2026-08-27)

- **Exact source clause.** Vasiu, *Integral canonical models of Shimura
  varieties of preabelian type*, arXiv:math/0307098, Theorem 6.5.1.1(b): for
  every abelian-type Shimura variety with the fixed adjoint datum, there is an
  isogeny from the derived group of the constructed Hodge-type cover to the
  derived group of that realization.
- **Narrow source boundary.** `ModularCurveLiteralSemantics.VasiuTheorem6511b`
  is proposition-valued and indexed by the constructed modular `SL₂`, the
  literal modular adjoint datum, and every actual
  `AbelianTypeRealization`. It asserts existence of an actual represented
  central isogeny and contains no chosen family, integral model, canonical
  model, or transfer conclusion.
- **Lean construction and direct consumer.** The modular
  `correctedGoodHodgeCoverSourceData` constructor applies classical choice to
  this theorem and fills `CorrectedGoodHodgeCoverSourceData.derivedIsogeny`
  internally. The constructor no longer accepts a caller-selected family of
  morphisms.
- **A/B/C classification.** Rule **B**, `B_SRC`. The named dependency
  `caller_modular_derived_isogeny_family` is retired from the actual modular
  good-cover path and replaced by the semantically prior exact source theorem.

## R1E standard modular reductive closure fixed internally (2026-08-27)

- **Actual semantic specialization.** `StandardModularReductiveClosureAtP`
  is indexed by the constructed standard rank-two symplectic action and
  `ℤ_(p)`-lattice. At that context `GL₂ = GSp₂`, so the represented integral
  closure is the fixed standard `GL₂/ℤ_(p)` model.
- **Exact source clause.** Reductivity of this fixed represented model is the
  already recorded `SGA3StandardGL2Reductivity`, cited to SGA 3, Exposé XXII
  §1.13 and Exposé XXIII §3.5. It contains no chosen closure, Shimura model,
  canonical model, target, or transfer conclusion.
- **Lean construction and direct consumer.** The internally fixed
  `standardModularEmbeddingBoundary` uses
  `StandardModularReductiveClosureAtP` and
  `StandardModularGoodEmbeddingAtP`. Theorems
  `standardModular_reductiveZariskiClosure` and
  `standardModular_goodEmbedding` derive their truth from standard integral
  reductivity and `p ≥ 5`. The modular
  `correctedGoodHodgeCoverSourceData` constructor consumes these values and no
  longer accepts a caller-selected good-embedding boundary, a reductive
  Zariski-closure proposition, or a Corollary 5.8.6 instance.
- **A/B/C classification.** The fixed semantic specialization and deductions
  are internal; the retained reductivity theorem is the existing Rule-B
  `B_SRC` input on the actual standard model. The named dependency
  `caller_modular_reductive_zariski_closure` is retired from the modular
  good-Hodge-cover path.

## R1E distinct modular toric target core (2026-08-27)

- **Actual objects constructed.** `ModularCurveToricTarget.group` is the
  represented direct product `GL₂ × Gₘ`. `toCover` is its first projection and
  `toAdjoint` is the composite with the constructed `GL₂ → PGL₂` quotient.
  The real Hodge morphism `h` pairs the actual modular Hodge morphism with the
  trivial central-torus morphism, and `h_projects_to_modular_h` proves the
  defining projection equation. The actual closed subgroup `derived` is the
  kernel of `(det, torus-coordinate)`, i.e. the represented candidate
  `SL₂ × {1}`.
- **Nondegeneracy.** `exists_distinct_points_same_cover_image` constructs two
  distinct rational points of the target with the same image in the cover,
  using the nonidentity point `2 ∈ Gₘ(ℚ)`. Thus the candidate is not the
  already-known cover repackaged as a transfer target.
- **Direct production types.** The modular literal datum has a fixed `target`
  case, and `target_isShimuraPair`, `targetToCover_mapsDatum`, and
  `targetToAdjoint_mapsDatum` provide the exact semantic fields demanded by
  `CorrectedPreabelianTransferData` for this target.
- **Source decision.** SGA 3, Exposé XIX, Definition 2.7 gives the intrinsic
  definition of reductivity and makes product stability mathematically
  immediate, but it is not an exact theorem in the form of this repository's
  chosen `AffineGroupHopf.IsReductive` predicate, which means existence of a
  specific split-root-datum package. No source input is recorded for that
  translation.
- **A/B/C classification.** The carriers, maps, Hodge morphism, projection
  theorem, nondegeneracy witness, and derived kernel are internal. The fixed
  product reductivity statement is Rule C / MISSING: prove it by combining the
  existing split data for `GL₂` and `Gₘ`. The remaining identification of the
  constructed kernel with the modular cover `SL₂` and its induced isogeny
  squares is likewise mathematical work, not part of a source boundary.

## R1E modular target derived image (2026-08-27)

- **Actual mathematical construction.** The morphism
  `coverDerivedEmbedding : SL₂ → GL₂ × Gₘ` is induced on coordinates by
  the quotient map defining the modular determinant kernel and the counit of
  the extra Laurent coordinate. Its coordinate map is surjective, so it is an
  actual closed immersion with image `SL₂ × {1}`.
- **Lean identification.** `derivedImage` is the Hopf-kernel image attached to
  that surjective coordinate map. The Hopf-algebra first isomorphism theorem
  gives `coverDerivedIdentification`, proves it is an actual represented-group
  isomorphism, and proves that its composite with the image inclusion is the
  original closed immersion. These declarations directly supply the
  `coverDerivedIdentification` and `coverDerivedIdentification_isIso`
  mathematics needed by `CorrectedPreabelianTransferData`.
- **A/B/C classification.** Rule **C**, proved internally. No classical source
  theorem, target model, canonical model, or transfer conclusion is assumed.
  The separate equality of this image presentation with the already
  constructed kernel of `(det, torus-coordinate)` remains a mathematical
  comparison only if a later direct consumer requires that exact presentation.
- **Verification status.** The direct focused target module passes. Its
  importing consumer requires the requested fresh focused `.olean` before the
  named caller dependency can be recorded as retired.

## R1E target derived image consumed by the transfer carrier (2026-08-27)

- **Public semantic correction.** `CorrectedPreabelianTransferData` no longer
  carries a caller-selected target derived closed subgroup, a separately
  selected isomorphism from the cover derived group, or a caller proof that
  the selected morphism is an isomorphism.
- **Actual construction.** The carrier retains only
  `coverDerivedEmbedding : G₁^der → G₂` and its actual closed-immersion
  assertion, expressed as coordinate surjectivity. `DerivedImageData.image`
  constructs the target derived subgroup as its scheme-theoretic image.
  `DerivedImageData.identification` is the Hopf first-isomorphism map, while
  `identification_isIso` and `identification_commutes` prove its bijectivity
  and factorization through the actual target inclusion.
- **Direct consumers.** The derived `D.targetDerived`,
  `D.coverDerivedIdentification`, and
  `D.coverDerivedIdentification_isIso` feed the existing target-to-base and
  target-to-cover finite-map data and every later Va3 transfer consumer. The
  concrete modular supplier is
  `ModularCurveToricTarget.coverDerivedEmbedding` with
  `coverDerivedEmbedding_surjective`.
- **A/B/C classification.** Rule **C**, internal Hopf-algebra first
  isomorphism mathematics. No source boundary, canonical-model assertion, or
  transfer conclusion is introduced. The named dependency
  `caller_modular_target_derived_isogeny` is retired from the public carrier;
  the independent target-to-base derived central isogeny remains open.
- **Verification status.** Direct focused checking of
  `CorrectedPreabelianTransferSourceData.lean` passes. A single focused build
  request remains so the importing modular literal-semantics source can see
  the refreshed carrier.

## R1E target reflex prime constructed by lying over (2026-08-27)

- **Actual mathematical construction.** For an inclusion of actual reflex
  fields `E ⊆ F`, `ReflexNumberField.ringOfIntegersHom_finite` proves the
  induced map `𝓞_E → 𝓞_F` is module-finite and therefore integral.
  The going-up theorem constructs a prime of `𝓞_F` whose contraction is any
  selected prime of `𝓞_E`. `ReflexPrimeDatum.lift` performs this construction;
  `lift_liesOver` proves the exact contraction equality. The reflexive case
  preserves the original prime and induces an actual equivalence of the two
  local rings.
- **Public semantic correction.** `CorrectedPreabelianTransferData` no longer
  carries caller-selected `targetPrime` and `targetPrime_liesOver` fields.
  It retains only the semantically prior actual base prime and actual inclusion
  `baseReflexField_le`; the target prime and lies-over relation are derived
  internally. Existing direct consumers—the two finite Shimura quadruple maps,
  the localized arithmetic map, target-prime base change, and the transfer
  theorem—continue to use `D.targetPrime` and `D.targetPrime_liesOver`, now as
  constructed declarations.
- **A/B/C classification.** Rule **C**, internal established commutative
  algebra using Mathlib's going-up theorem. No new B_SRC theorem is retained,
  and no Shimura model, normalization, canonical-model property, or transfer
  conclusion is assumed. The named public dependency
  `caller_target_prime_and_liesover` is retired globally from the transfer
  carrier.
- **Verification status.** The two focused `/private/tmp` probes and direct
  focused checking of `CorrectedPreabelianTransferSourceData.lean` pass. A
  single focused build request remains so importing modular and Target-M
  consumers can see the refreshed carrier.

## R1E target-to-cover derived square constructed from the actual immersion (2026-08-27)

- **Public semantic correction.** `CorrectedPreabelianTransferData` no longer
  asks for the final equality expressing the target-to-cover restriction as
  the inverse of the internally constructed derived-group identification.
  It retains only the actual-morphism square
  `targetToCover_coverDerivedEmbedding_commutes`, indexed by the supplied
  closed immersion of the cover derived group into the target.
- **Internal mathematical deduction.** The Hopf first-isomorphism theorem
  factors the actual immersion through its scheme-theoretic image. Composing
  that factorization with the canonical inverse of the identification and
  applying associativity proves `targetToCover_derived_commutes`. The derived
  theorem is consumed unchanged by `targetToCoverFiniteMap`; callers no longer
  state its conclusion.
- **Source shape.** Va3 Remark 3.2.7(10) identifies the relevant derived groups,
  and Va3 §2.4's finite-map vocabulary requires compatibility of the derived
  restriction with the whole-group morphism. No external theorem is used in
  the Lean deduction.
- **A/B/C classification.** Rule **C**, internal represented Hopf-algebra
  mathematics. No B_SRC input, target model, canonical-model assertion, or
  transfer conclusion is introduced. The named public dependency
  `caller_target_to_cover_derived_commutes` is retired and replaced by a
  strictly weaker semantically prior square on the actual immersion.
- **Verification status.** The focused `/private/tmp` probe and direct focused
  checking of `CorrectedPreabelianTransferSourceData.lean` pass, including the
  finite-map consumer. A single focused build request remains so downstream
  modular and Target-M imports can see the refreshed carrier.

## R1E represented isomorphisms are central isogenies (2026-08-27)

- **Actual mathematical theorem.**
  `AffineGroupHopf.Hom.IsIsomorphism.isCentralIsogeny` proves that a
  represented affine-group isomorphism has kernel equal to the actual trivial
  closed subgroup. The proof identifies the two augmentation ideals under the
  bijective coordinate Hopf map; the existing trivial-subgroup theorems then
  give centrality, module-finiteness, and flatness, and coordinate bijectivity
  supplies fppf surjectivity.
- **Public semantic correction.** `CorrectedPreabelianTransferData` no longer
  carries `targetToCover_derived_isCentralIsogeny`. Its internally constructed
  inverse derived-group identification is automatically a central isogeny,
  and the derived theorem is the exact input used by `targetToCoverFiniteMap`.
- **A/B/C classification.** Rule **C**, internal represented Hopf-algebra
  mathematics. No source theorem, target model, canonical-model assertion, or
  transfer conclusion is retained.
- **Verification status.** The scratch probe and the direct focused source
  check of `AffineGroupMorphismProperties.lean` pass. After the focused build
  of that module, direct focused checking of
  `CorrectedPreabelianTransferSourceData.lean` also passes with
  `targetToCoverFiniteMap` consuming the derived theorem. Therefore the named
  dependency `caller_target_to_cover_derived_iscentralisogeny` is retired from
  the public transfer carrier.

## R1E base adjoint derived group constructed internally (2026-08-27)

- **Actual mathematical construction.** The base group carried by
  `CorrectedGoodHodgeCoverSourceData` is the actual adjoint group.  Its
  derived subgroup on the preabelian transfer path is therefore fixed as the
  whole represented adjoint group, rather than supplied as a second closed
  subgroup.  The actual restriction of `targetToBase` lands in this subgroup
  by the zero defining ideal.
- **Public semantic correction.** `CorrectedPreabelianTransferData` no longer
  has fields `baseDerived` or `targetToBase_mapsDerived`.  The declarations of
  those names are now an internal abbreviation and theorem.  The retained
  `derivedIsogeny_isCentralIsogeny` is still the mathematical certificate that
  the actual induced restriction is the required central isogeny; it does not
  allow a caller to select its codomain or its landing square.
- **A/B/C classification.** Rule **C**, internal represented-group
  mathematics.  No B_SRC input, product-reductivity assertion, target model,
  canonical-model assertion, or transfer conclusion is introduced.  The
  named public dependency `caller_base_derived_and_landing` is retired.
- **Verification status.** `/private/tmp/BaseDerivedWholeProbe.lean` and the
  direct focused check of
  `RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`
  pass.  No focused build or broad regression was run.

## R1E central isogeny transported off the constructed derived image (2026-08-27)

- **Internal mathematical theorem.** If a represented affine-group morphism
  becomes a central isogeny after precomposition by an actual represented
  isomorphism, then the original morphism is a central isogeny.
  `kernel_comp_isomorphism_eq_transport` identifies the two actual Hopf
  kernels through transport along the coordinate bialgebra equivalence, and
  `AffineGroupHopf.Hom.IsCentralIsogeny.of_comp_isomorphism` transports
  centrality on algebra-valued points, module-finiteness, module-flatness, and
  fppf surjectivity.
- **Source-facing role.** The theorem allows the modular transfer adapter to
  state any remaining exact source input on the semantically prior actual map
  `SL₂ → PGL₂`, rather than on the later scheme-theoretic image chosen by
  `DerivedImageData`. The image-level central-isogeny fact required by
  `CorrectedPreabelianTransferData.targetToBaseFiniteMap` is then a Lean
  deduction.
- **A/B/C classification.** Rule **C**, proved internal represented-group
  mathematics. No new B_SRC boundary, integral model, canonical model, or
  transfer conclusion is introduced. The public caller dependency is advanced
  but not yet retired pending the focused dependency build and direct consumer
  migration.

## R1E target-to-base derived central isogeny derived from the actual composite (2026-08-27)

- **Semantically prior source-facing input.** The preabelian carrier now asks
  only that the actual composite from the constructed Hodge-cover derived
  group through the target to the actual adjoint group is a central isogeny,
  after the canonical factorization through the whole adjoint subgroup. This
  statement precedes the scheme-theoretic image used to present the target
  derived group.
- **Internal mathematical deduction.** The theorem
  `derivedIsogeny_comp_coverDerivedIdentification` identifies the pullback of
  the image-level restriction along the Hopf first-isomorphism with that actual
  composite. `AffineGroupHopf.Hom.IsCentralIsogeny.of_comp_isomorphism` then
  transports centrality, finite flatness of the kernel, and fppf surjectivity
  to the image-level restriction.
- **Public semantic correction and direct consumer.** The field
  `derivedIsogeny_isCentralIsogeny` is removed from
  `CorrectedPreabelianTransferData`; a theorem of that name is derived
  internally and is consumed unchanged by `targetToBaseFiniteMap`. The named
  dependency `caller_target_to_base_derived_central_isogeny` is therefore
  retired by strict replacement with the smaller actual-morphism input
  `coverDerivedToBase_isCentralIsogeny`.
- **A/B/C classification.** Rule **C**, internal represented Hopf-algebra
  mathematics. No B_SRC theorem, product-reductivity assertion, integral
  model, canonical model, or transfer conclusion is introduced.
- **Verification status.** Direct focused checking of
  `CorrectedPreabelianTransferSourceData.lean` passes, including the finite-map
  consumer. A single focused build request remains for downstream importing
  modular probes.

## R1E standard modular `SL₂ → PGL₂` central isogeny (2026-08-27)

- **Exact source clause.** SGA 3, Exposé XXII, Proposition 4.2.10
  characterizes central isogenies of split reductive groups by the induced
  root-datum map; Remark 4.2.11(a) identifies the kernel with the diagonalizable
  group attached to the finite cokernel. Applied to the standard type-`A₁`
  root datum, this is the central isogeny `SL₂ → PGL₂`.
- **Actual objects indexed.** `standardCoverDerivedToAdjoint` is the restriction
  of the already constructed `GL₂ → PGL₂` quotient to the actual
  determinant kernel `ModularCurveDerived.specialLinear`, factored through the
  internally fixed whole adjoint derived subgroup.
  `SGA3StandardSL2AdjointCentralIsogeny` states only that this actual map is an
  `AffineGroupHopf.Hom.IsCentralIsogeny`.
- **Internal deduction and direct consumer.** The constructed product
  projection proves that `SL₂ → GL₂ × Gₘ → PGL₂` equals the standard
  map. `targetCoverDerivedToAdjoint_isCentralIsogeny` therefore supplies the
  exact central-isogeny clause needed by
  `CorrectedPreabelianTransferData.coverDerivedToBase_isCentralIsogeny` on the
  modular target path.
- **A/B/C classification.** Rule **B**, `B_SRC`. The theorem is semantically
  prior and contains no integral model, canonical model, normalization,
  pro-étale assertion, or transfer conclusion. The modular dependency is
  advanced from MISSING to NARROW_B_SRC; it is not yet marked retired before
  the downstream modular carrier constructor consumes it.
- **Verification status.** The scratch probe and direct focused check of
  `RequestProject/Vasiu/ModularCurveToricTarget.lean` pass. One focused build
  request remains for its importing literal-semantics consumer.

## R1E standard modular `SL₂ → PGL₂` theorem consumed (2026-08-27)

- **Direct production consumer.** After the focused refresh of
  `CorrectedPreabelianTransferSourceData`,
  `ModularCurveLiteralSemantics.correctedPreabelianTransferData` elaborates
  with the distinct target `GL₂ × Gₘ`, its constructed derived embedding, and
  the actual target-to-adjoint composite fixed internally.
- **Source input retained.** The constructor accepts only
  `SGA3StandardSL2AdjointCentralIsogeny`, indexed by the actual standard
  restriction `SL₂ → PGL₂` and cited to SGA 3, Exposé XXII, Proposition
  4.2.10 and Remark 4.2.11(a). The target-ordered and image-level central
  isogenies are Lean deductions from the proved map equality and transport
  across the constructed derived-group isomorphism.
- **Dependency status.** The named caller dependency
  `caller_cover_derived_to_base_central_isogeny` is retired from the modular
  public transfer path and replaced by this narrower semantically prior
  `B_SRC` theorem. No target integral model, canonical model, normalization,
  pro-étale assertion, or transfer conclusion is contained in the source
  boundary.
- **Verification status.** Direct focused
  `lake env lean RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`
  passes. The only integration correction rewrites the already computed
  modular reflex field to `ℚ` before proving the toric-field inclusion; it
  adds no mathematical dependency.

## R1E modular base prime constructed from the rational prime (2026-08-27)

- **Actual mathematical construction.** `ratReflexRingEquiv` identifies the
  ring of integers of the bottom intermediate field
  `ℚ ⊂ AlgebraicClosure ℚ` with `ℤ`. For the prime used by the integral-model
  data, `basePrime p hp` pulls the actual ideal `(p) ⊂ ℤ` back across this
  equivalence and transports it along the proved equality of the modular
  adjoint reflex field with `ℚ`. Primality follows from primality of `(p)`.
- **Direct production consumer.** The modular
  `correctedPreabelianTransferData` constructor no longer accepts a
  caller-selected `ReflexPrimeDatum`. Its base model, finite-level tower,
  cover model, generic map, and both ICM predicates are all indexed by the
  internally constructed `basePrime p hp`, which is also the value stored in
  `CorrectedPreabelianTransferData.basePrime`.
- **A/B/C classification.** Rule **C**, internal number-field and ideal
  mathematics. No B_SRC theorem, canonical-model existence assertion,
  normalization, pro-étale statement, or transfer conclusion is introduced.
  The named public dependency `caller_modular_base_prime` is retired.
- **Verification status.** `/private/tmp/ModularBasePrimeProbe.lean` and the
  direct focused check of
  `RequestProject/Vasiu/ModularCurveLiteralSemantics.lean` pass.

## R1E modular target integral model and level maps constructed (2026-08-27)

- **Actual mathematical construction.** `standardTargetIntegralGroup` is the
  represented product of the standard integral `GL₂/ℤ_(p)` model and
  `Gₘ/ℤ_(p)`. `standardTargetGenericFibreEquiv` combines base change of tensor
  products with the constructed general-linear and Laurent-coordinate
  equivalences, identifying its generic fibre with the actual distinct target
  `GL₂ × Gₘ`. `standardTargetIntegralModel` therefore requires only
  reductivity of this fixed integral represented group; it does not allow a
  caller to choose an integral model.
- **Integral morphisms and direct consumer.** The fixed product projection
  extends `ModularCurveToricTarget.toCover` integrally. Its composite with the
  standard integral `GL₂ → PGL₂` quotient extends
  `ModularCurveToricTarget.toAdjoint`. The two generic-fibre squares are proved
  on actual coordinate generators, and
  `IntegralModelAtP.map_hyperspecialLevel_le` derives both hyperspecial-level
  containments. `ModularCurveLiteralSemantics.correctedPreabelianTransferData`
  consumes the constructed model and the two derived containments internally.
- **Source shape and classification.** Va3 §2.4 and Lemma 6.2.3 require the
  actual maps of hyperspecial levels. Their construction here is Rule **C**,
  internal represented Hopf-algebra and integral-point mathematics; no B_SRC
  theorem is added. The still-missing custom split-root-datum theorem is
  exactly reductivity of the fixed represented product over `ℤ_(p)` (and its
  rational counterpart), not existence of a caller-selected model or either
  level assertion.
- **Dependency status.** The public dependency
  `caller_modular_target_integral_model_and_levels` is retired. Public-path
  semantic freedom strictly decreases by removal of the model choice and the
  two containment assertions; `B_SRC`, transfer-cone `B_ORACLE`, and `B_TOY`
  are unchanged.
- **Verification status.** `/private/tmp/TargetIntegralModelProbe.lean`, direct
  focused checking of
  `RequestProject/Vasiu/ModularCurveLiteralSemantics.lean`, the removed-field
  signature search, and `git diff --check` pass.

## R1D full modular Shimura tower and finite-adelic action (2026-08-27)

- **Exact source clause.** Va3 §2.8 defines the canonical model of the full
  Shimura variety as a model carrying the continuous `G(𝐸_f)`-action and
  states the special-point formula `τ[h,a] = [h,a r(τ)]`. A fixed
  right-`K` quotient does not carry right translation by arbitrary
  `G(𝐸_f)` unless the translator normalizes `K`; the action therefore belongs
  first on the full tower, before passage to level.
- **Actual mathematical construction.** `FullComplexUniformizationRel` is the
  rational-left relation on the already constructed modular Hodge domain
  times represented `GL₂(𝐸_f)`. Its reflexivity, symmetry, and transitivity
  are proved, producing `ComplexShimuraTowerPoints`. The function
  `towerRightTranslate` is proved independent of rational representatives and
  satisfies the identity and multiplication laws. `towerToLevel` is the
  canonical projection to every existing `ComplexShimuraPoints K`.
- **A/B/C classification and dependency status.** Rule **C**, internal
  quotient and group-action mathematics. No Artin reciprocity map, canonical
  model, scheme, B_SRC theorem, oracle, or transfer conclusion is asserted.
  `caller_modular_canonical_model_geometry` is advanced but not retired; the
  next consumer is the full-tower special-point reciprocity predicate used on
  the path to `correctedPreabelianTransferData`.
- **Verification status.** `/private/tmp/ModularFullTowerProbe.lean` and direct
  focused checking of
  `RequestProject/Vasiu/ModularCurveComplexUniformization.lean` pass. The
  downstream special-point module requires the requested focused `.olean`
  refresh before its consumer can be checked.

## R1D source-faithful modular CM locus (2026-08-27)

- **Exact source clause.** Va3 §2.4.2 defines a special pair as an injective
  map `(T,{h}) → (G,X)` with `T` a torus. Va3 §2.8 imposes the canonical
  reciprocity formula on the points `[h,a]` coming from every such special
  pair. Thus, for the fixed `GL₂` representation, specialness is detected by
  a noncentral rational endomorphism commuting with the represented Hodge
  complex structure; rationality of the complex-structure matrix itself is
  only a strict special case and cannot define the full CM locus.
- **Actual mathematical correction.** `IsSpecialHodgePoint` now records an
  actual `GL₂(ℚ)` point whose real scalar extension commutes with the Hodge
  matrix and whose matrix is not in the actual group-theoretic centre. The
  standard imaginary matrix supplies a proved noncentral witness.
  Conjugation preserves both commutation and noncentrality, so this predicate
  descends to the fixed-level quotient as `IsSpecialPoint` and to the full
  tower as `IsSpecialTowerPoint`. `standardSpecialTowerPoint_isSpecial` and
  `towerToLevel_isSpecial` connect the full-tower source formula to every
  existing level quotient.
- **A/B/C classification.** Rule **C**, internal matrix/group mathematics.
  No reciprocity map, canonical-model assertion, scheme, integral model,
  source theorem, oracle, or transfer conclusion is introduced. The next
  internal source prerequisite is the represented quadratic centralizer torus;
  only after that actual object exists can Va3 §2.7/global Artin reciprocity be
  retained as a narrow actual-object-indexed `B_SRC` theorem.
- **NEWLY DISCOVERED level-index mismatch.** The production
  `ModelGeometryBoundary.genericShimuraVariety` is currently indexed by a
  subgroup of `G(ℚ)`, while Va3 §§2.8 and 3.2 attach canonical geometry to
  finite-adelic level, with a hyperspecial subgroup at `p` and an away-from-`p`
  level/action. This is tied directly to constructing the generic Shimura
  variety consumed by `CorrectedPreabelianTransferData`; it must be resolved
  by an actual level construction, not by choosing an arbitrary scheme.
- **Verification status.** Direct focused source checking and a focused build
  of `RequestProject.Vasiu.ModularCurveSpecialPoints` pass; the downstream
  focused source check of `ModularCurveLiteralSemantics` also passes.

## R1D represented standard CM subgroup (2026-08-27)

- **Source-facing object.** The standard special pair in the modular `GL₂`
  datum uses the quadratic CM torus whose matrices have shape
  `[[a,-b],[b,a]]`. This is the concrete group underlying
  `Res_{ℚ(i)/ℚ} Gₘ`; it is semantically prior to the reciprocity map of Va3
  §2.7 and to the canonical-model formula of §2.8.
- **Lean construction.** `ComplexMultiplicationTorus` defines the two
  coordinate relations over an arbitrary commutative base, proves their span
  stable under comultiplication, counit, and antipode, and constructs the
  resulting represented closed subgroup of `GL₂`. The point criterion is
  proved on every algebra-valued point. At the rational specialization,
  `rationalImaginaryPoint_mem_standardCMTorus` and
  `exists_standardCMTorusImaginaryPoint` prove that multiplication by `i`
  lifts to an actual point of the represented subgroup.
- **Honesty boundary.** This cycle does not yet identify the rational
  subgroup's real base change with the previously constructed Deligne torus,
  and therefore does not yet claim a formal `Res_{ℚ(i)/ℚ} Gₘ` theorem or a
  completed special-pair factorization. The next Rule C statement is exactly
  that base-change comparison and factorization of the modular Hodge map.
- **Classification and verification.** Rule **C**, with no B_SRC, B_SEM,
  B_ORACLE, B_TOY, scheme, canonical-model, integral-model, or transfer
  assertion added. The probe, direct focused source checks, focused builds of
  `ComplexMultiplicationTorus` and `ModularCurveSpecialPoints`, downstream
  `ModularCurveLiteralSemantics`, and `git diff --check` pass.

## R1D standard modular CM special-pair factorization (2026-08-27)

- **Source-facing objects.** The rational group is the already constructed
  matrix-shape closed subgroup of represented `GL₂/ℚ`; its inclusion is an
  actual closed immersion. Its real form is obtained by base-changing that
  actual closed subgroup and taking the resulting quotient affine group.
- **Lean construction.** In
  `RequestProject.Vasiu.ModularCurveCMSpecialPair`, the represented `GL₂`
  coordinate base-change equivalence carries the extended rational shape
  ideal exactly to the real shape ideal. Hence transport identifies the
  base-changed subgroup with the direct real CM subgroup. The induced quotient
  coordinate equivalence identifies this real quotient with
  `DeligneTorus.affineGroup`. The modular Hodge morphism factors through the
  quotient, and `hToRealTorus_isIsomorphism` proves that factor is an actual
  represented-group isomorphism.
- **Source role.** This is the concrete standard special-pair object required
  before applying the reciprocity construction in Va3 §2.7 and the canonical
  model formula in Va3 §2.8. It contains no reciprocity assertion, scheme,
  canonical model, integral model, or transfer conclusion.
- **A/B/C classification.** Rule **C**, internal Hopf-algebra and
  scalar-extension mathematics. `B_SRC`, `B_SEM`, transfer-cone `B_ORACLE`,
  and `B_TOY` are unchanged. The next boundary may be the narrow
  actual-object-indexed Va3 §2.7 Artin-reciprocity theorem; this entry does not
  pre-assert it.
- **Verification status.** The `/private/tmp` probe and direct focused source
  check of `ModularCurveCMSpecialPair.lean` pass. A single focused build request
  is recorded before checking its importing special-point consumer.

## R1D standard modular CM reciprocity target and source boundary (2026-08-27)

- **Exact source clause.** Va3 §2.7, lines 941--965, defines
  `r(T,{h}) : Gal(E^ab/E) → T(𝔸_f)/closure(T(ℚ))` by applying the
  cocharacter norm to the finite part of an idele mapping to the Galois
  element under Artin reciprocity; the normalization sends a uniformizer to
  geometric Frobenius. Va3 §2.8, lines 967--990, uses this map only afterward
  in the special-point Galois equation.
- **Actual mathematical construction.** New focused module
  `RequestProject.Vasiu.ModularCurveCMReciprocity` embeds the already
  constructed standard CM torus into represented `GL₂(𝔸_f)`, proves directly
  from the matrix-shape equations that its finite-adelic point subgroup is
  commutative, constructs the diagonal image of its actual rational points,
  and forms the exact topological quotient
  `T(𝔸_f)/closure(T(ℚ))`. Automorphisms fixing `i` are an actual subgroup of
  the existing `Aut_ℚ(ℂ)` carrier.
- **Retired source claim.** The former
  `Va3Section27StandardCMReciprocity` supplied-map interface, its representative
  choice, its scheme-side predicate, and its isomorphism transport theorem are
  deleted. Surjectivity alone did not identify its map with global Artin
  reciprocity or a reflex norm. The interface must not be restored under a new
  name.
- **A/B/C classification and status.** The quotient construction,
  commutativity proof, arbitrary-coordinate point, and left/right Hecke square
  are Rule **C** internal mathematics. The donor FLT repository proves the
  finite-abelian idelic Artin theorem, but its 328-module Lean-4.33 closure is
  not yet a checked standalone port to this Lean-4.28 repository. It is no
  longer classified as a caller-supplied source map. The standalone
  `FLT.geometricReciprocity` adapter already proves the mandatory convention
  inversion and preserves both kernel and surjectivity; it assumes no Artin
  existence theorem.
  `caller_modular_canonical_model_geometry` is advanced but not retired:
  the equation is presently for the standard CM pair, while Va3 §2.8 requires
  every special pair and the production level-index adapter remains open.
- **Verification.** After the focused `ModularCurveSpecialPoints.olean`
  refresh, `lake env lean
  RequestProject/Vasiu/ModularCurveCMReciprocity.lean` passes. The surviving
  theorem is the coordinate-level left-reciprocity/right-Hecke associativity
  square; it neither assumes nor constructs the Artin/reflex-norm map. No broad
  build, audit-root build, global report, R6/R7 regression, or retired semantic
  harness ran.

## Revision 5 hostile-audit reconciliation (2026-08-27)

- **Status taxonomy.** The four Va3 milestones are frozen as K-IMP conditional
  implementation-complete. K-CERT, M0-T and M1 remain open. Historical
  statements that identify K-IMP with Target M are withdrawn.
- **Reductivity defect.** The current
  `AffineGroupHopf.IsReductive = Nonempty SplitReductiveDatum` is reclassified
  as `B_DEFECT`: its fields express flat weighted-root generation, not
  reductivity. Existing `SGA3StandardGL2Reductivity`, target-product
  reductivity, AE.3 reductivity and integral-model claims use this weak type.
  No such theorem is source-certified until the predicate is replaced or the
  consumer is migrated to a source-faithful actual-object theorem.
- **Level mismatch.** `IntegralModelAtP.hyperspecialLevel` is the image of
  `Z_(p)`-points in `G(ℚ)`. It is reclassified as a rational integral
  intersection, not Va3's `G(Z_p) <= G(Q_p)`. Generic varieties and finite
  maps indexed by these rational subgroups carry `B_MISMATCH` until actual
  p-adic and finite-adelic compact-open levels are constructed.
- **Other confirmed carrier defects.** `IsWeilRestrictionOf` lacks naturality;
  the healthy-regular class and generic Shimura schemes remain caller-selected;
  the production R3 UVE route uses group-only rather than linear
  universality; the p-divisible carrier is under-typed; no positive-dimensional
  abelian scheme is constructed.
- **Production reachability.** No current declaration constructs
  `ActualTargetMSpineInput` from modular data. The new `M1Production` root now
  imports `ModularCurveLiteralSemantics` and current CM reciprocity, but import
  reachability is not counted as removal of a mathematical input.
- **Post-baseline repairs preserved.** The corrected noncentral-centralizer CM
  locus, full-tower descent/action, standard represented CM subgroup,
  real special-pair factorization and standard reciprocity transport are valid
  post-`5ea2190` advances. They supersede the review's rational-matrix
  special-point criticism, but do not construct a complex Shimura scheme or
  canonical model.
- **Active A/B/C decision.** The next edge is Rule C/source-translation work:
  separate weighted-root generation from genuine reductivity and formalize a
  source-faithful replacement. Exact SGA3 results for fixed standard groups may
  remain narrow B_SRC only after the reductivity proposition itself has honest
  mathematical content. An empty proposition token is forbidden.
- **Policy.** The global semantic audit/report subsystem remains retired.
  `docs/reports/HOSTILE_AUDIT_RECONCILIATION_REV5.md` records the detailed
  evidence and `CURRENT_FRONTIER.md` is the live dependency inventory.

## Stage 1 fixed standard modular model identification (2026-08-27)

- **Mathematical construction.** `StandardModularGroupModels.lean` defines a
  finite list of the fixed represented models currently used by the modular
  cover and target (`G_m`, `GL2`, and `GL2 x G_m`). A certificate contains an
  actual coordinate Hopf-algebra isomorphism to one of those models. It
  transports along represented-group isomorphisms and therefore cannot be
  supplied merely from the old weighted-root-generation datum.
- **Flatness theorem.** Generic `GL2` coordinate flatness is proved from
  flatness of the multivariate polynomial ring, flatness of localization away
  from the universal determinant, and transitivity. Tensor-product flatness
  gives the product case; no use is made of `AffineGroupHopf.IsReductive`.
- **Production use and scope.** `M1Production.modularGroupStandardModel` uses
  the certificate for the actual rational modular group. This is a narrow
  fixed-model source translation, not an intrinsic definition of reductivity,
  and it does not yet migrate `IntegralModelAtP` or certify `PGL2`.
- **Classification.** Rule **C** for the isomorphism and flatness mathematics.
  No B_SRC theorem, oracle, canonical model, level, or transfer conclusion is
  introduced.
- **Verification.** The scratch reductivity-semantics probe, focused production
  source check, focused module build, and `M1Production.lean` source check
  pass. No broad build or retired audit/report command ran.

## Stage 1 fixed integral models and actual p-adic levels (2026-08-27)

- **Assumption removal.** `StandardModularIntegralModels.lean` introduces a
  narrow carrier consisting of a represented group over `Z_(p)`, an actual
  fixed-standard-model identification, and an actual generic-fibre Hopf
  equivalence. Its `GL2` and `GL2 x G_m` constructors take no reductivity
  parameter. The new M1 path therefore does not consume
  `SGA3StandardGL2Reductivity` or the target-product instance of the defective
  predicate. The legacy `IntegralModelAtP` carrier is not silently relabeled.
- **Actual local arithmetic.** `StandardModularPAdicLevel.lean` proves
  prime-to-`p` integers are units in `Z_p`, constructs the localization map
  `Z_(p) -> Z_p`, proves compatibility of the routes through `Z_p` and `Q`,
  and establishes the required scalar towers.
- **Actual group level.** Integral points of each fixed model map through the
  generic-fibre comparison to the rational group's `Q_p`-points. The map is
  proved injective using injectivity of `Z_p -> Q_p`, the base-change point
  equivalence, and the generic-fibre group isomorphism. Its range is the
  literal subgroup `G(Z_p) <= G(Q_p)`. `M1Production` constructs this subgroup
  for both cover and target.
- **Classification.** Rule **C**. No compactness, openness, away-from-`p`
  factor, finite-adelic assembly, canonical model, B_SRC theorem, or transfer
  conclusion is asserted.
- **Verification.** Both probes pass. Focused production source checks and
  focused `.olean` builds pass for the integral-model and p-adic-level modules;
  the final focused source check of `M1Production.lean` passes. No broad build
  or retired audit/report command ran.

## Revision 5.1 modular closure and current source boundary (2026-08-28)

- **Adelic levels.** The cover, adjoint, and toric target now have actual
  p-adic, away-from-`p`, and full finite-adelic level carriers. All nine are
  proved compact open, and the target/cover/adjoint maps preserve the matching
  levels. Earlier entries classifying compactness or the target/adjoint levels
  as open are historical.
- **Smoothness descent.** Faithfully flat descent of smoothness is closed at
  ring and scheme level and consumed by the transfer path. It is no longer a
  residual standard-mathematics boundary.
- **Represented `PGL2`.** `StandardModularPGL2IntegralModel.lean` constructs the
  integral represented quotient. `StandardModularPGL2SplitReductive.lean` and
  `GL2AdjointSplitReductive.lean` construct its integral and rational rank-one
  torus, opposite roots, weight equations, and generation. These results prove
  the repository's current weighted-root-generation predicate directly; they
  do not repair that predicate's missing coroot/rank-one semantics.
- **Assumption removal.** The modular constructors no longer accept rational
  adjoint reductivity or any of the three integral reductivity inputs. The
  remaining adjoint source input is exactly
  `GL2Adjoint.adjointQuotient.IsFppfSurjective`, i.e. faithful flatness and
  finite presentation of the explicit coordinate map.
- **M1 assembly.** `M1Production.modularHonestM1Witness` fills the twelve proved
  modular anti-vacuity clauses at the exact dependent objects. It still takes
  `Va3Lemma623SourceData`, tower nonconstancy, and transfer nontriviality.
- **Source certification.** No modular producer exists for the seventeen-field
  Va3 package. `Q`, `SFF`, `T`, `G`, `V`, and `F` are material Va3 source
  mathematics. In particular the endpoint's open-immersion clause is supplied
  by `V.integral_isOpenImmersion`; this remains conditional, not derived.
- **Semantic boundary.** The modular good-embedding predicate is still a
  specialized stipulation, and `ModelGeometryBoundary.genericShimuraVariety`
  still permits a caller-selected scheme unrelated by its type to the group,
  datum, or level. The next semantic stage must use a source-faithful actual-
  object-indexed canonical-model interface.
- **Scope.** M1 is a modular `A1` nonvacuity test. The advertised `D_n^H`,
  `n >= 4`, theorem is a separate post-M1 target.
- **Verification.** Focused probes, production source checks, and named builds
  pass for the rational/integral `PGL2` proofs, literal-semantics assumption
  removal, and M1 assembly. No global audit/report or repository-wide build was
  run.

## Revision 5.3 flat model carrier and Corollary 5.8.6 wiring (2026-08-29)

- **Carrier correction.** `IntegralModelAtP` now records direct flatness and
  an actual generic-fibre isomorphism. It no longer claims reductivity through
  the legacy weighted-root-generation predicate. The represented
  `PGL2/Z_(p)` model is part of `FixedStandardIntegralModelAtP` and is consumed
  directly by the modular adjoint constructor.
- **Exact source clause.** Va3 Corollary 5.8.6 (source lines 4505--4511) is
  retained as the universal implication `VasiuCorollary586`: under
  `p >= max(5, dim(W)/2)`, a good lattice implies a good embedding.
- **Derived modular conclusion.** On the constructed rank-two context,
  `goodEmbeddingAtP_of_reductiveZariskiClosure` proves the numerical bound
  from `5 <= p`, combines the explicit perfect-form theorem with reductivity
  of the exact Zariski closure, and applies Corollary 5.8.6.
- **Fitted predicates retired.** The `HEq`-based
  `StandardModularReductiveClosureAtP`,
  `StandardModularGoodEmbeddingAtP`, and
  `standardModularEmbeddingBoundary` declarations are deleted. Production now
  exposes the source `GoodEmbeddingBoundary`, the corollary, and the exact
  modular closure premise instead of proving the desired conclusion by
  reflexivity.
- **Remaining source boundary.** This change does not formalize genuine SGA 3
  reductivity. Construction and identification of the represented modular
  Zariski closure, and source-faithful reductivity of that actual object,
  remain open. Flatness of fixed `GL2/Z_(p)` is not used as a substitute.
- **Verification.** The complete good-cover, transfer, and M1 constructor
  changes pass in one scratch probe. Focused production source checks pass for
  `ModularCurveLiteralSemantics.lean` and `M1Production.lean`; the literal
  module has a fresh focused `.olean`. No global audit/report or repository-
  wide build was run.
