# Corrected AE.3: exact `R₀` / `R` / `K` source-role audit

Date: 2026-08-12.  Toolchain `leanprover/lean4:v4.28.0`, Mathlib as pinned in
`lake-manifest.json`.

**Audit only.**  No Lean declaration was added, removed, retyped or migrated in
the round that produced this document.  The only repository changes are this
file, the three documentation updates listed in §8, and the decompression of a
primary source archive already present in the repository (§1.1).

---

## 0. Headline

1. **The primary text is present.**  Vasiu, *Integral canonical models of
   Shimura varieties of preabelian type* (`arXiv-math0307098v1.gz`) is in the
   repository and has been decompressed to `Va3_src/Va3_2003.tex`.  §4.3.6(3)
   and §4.3.7(3) can therefore be quoted, and the status of §4.3.6(3) is
   upgraded from `CHECKED_PARAPHRASE` to `SOURCE_EXACT` (§1.2).  This corrects
   `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md` §1.1, which stated that the
   §4.3.6(3) primary text is "not present here".
2. **The role conflation is confirmed and is worse than suspected.**  In the
   source, `R` is *reduced*, explicitly not integral, and the strict
   henselization of an integral `R₀ ⊆ R`.  The formal package asserts
   `IsDomain R` and `IsFractionRing R K`; with `K` a field the second already
   forces the first, so the defect is doubly encoded.
3. **A second, independent role error is recorded here for the first time.**
   The source's "generic fibre" in §4.3.4–§4.3.6 is **inversion of the
   uniformizer `π` of the discrete valuation ring `O`** (`R[1/π]`,
   `R₀[1/π]`, `(R/I_i)[1/π]`), not passage to a fraction field.  The fraction
   field `𝒦₀ = Frac(R₀)` occurs in §4.3.7(3) (the Zariski-closure remark that
   the current contraction machinery models) and, as `k̃₀`, only as the base of
   the geometric point `k̃` in §4.3.6(3).  The formal package has no `O` and no
   `π` at all.
4. **A third role error:** `nilradical : Ideal R` with `nilradical ^ n = ⊥` sits
   on the wrong ring.  In the source the nilpotent ideal `N` is the nilradical
   of the *overlap* ring `R₁₂ = R/(I₁+I₂)`.  Over the source's `R`, which is
   reduced, the field as typed is degenerate (`nilradical R = 0`).
5. **Route selected: A** (§7), with a recorded rider about the `π`-localization
   layer for Prompt 1.

---

## 1. Primary-source evidence

### 1.1 Availability

| archive | content | decompressed to |
| --- | --- | --- |
| `arXiv-math0307098v1.gz` | Vasiu, *Integral canonical models of Shimura varieties of preabelian type* (cited `[Va3]`) | `Va3_src/Va3_2003.tex` (AMS-TeX, one file) |
| `arXiv-math0208216v4.gz` | `GST` | `GST_src/ST.tex` (earlier round) |
| `arXiv-0811.2970v2.gz` | *Three methods …* | not needed here |

`SOURCE_LEDGER.md` §0 already lists the first archive as supplied; the AE.3
correction round of 2026-08-10 nevertheless treated the §4.3.6(3) text as
unavailable.  That was an error of the same kind the ledger had already
corrected once for `GST`.  It is corrected here.

All line numbers below refer to `Va3_src/Va3_2003.tex`.

### 1.2 §4.3.6(3), verbatim (lines 2824, 2835)

> 3) Let $R$ be a noetherian, reduced, faithfully flat, local $O$-algebra. Let
> $M$ be a free $R$-module of finite rank. Let $H^\prime$ be a reductive
> subgroup of $GL(M)_{R[\frac{1}{\pi}]}$. We assume there is a noetherian,
> integral, local $O$-subalgebra $R_0$ of $R$ such that $R$ is the strict
> henselization of $R_0$, $M$ is obtained by extension of scalars from a free
> $R_0$-module $M_0$ and $H^\prime$ is the pull back of a reductive subgroup
> $H^\prime_0$ of $GL(M_0)_{R_0[\frac{1}{\pi}]}$. We also assume the existence
> of a projector $\Pi$ of $\End(M)$ having the properties:
> — its image $\Lie$ is such that $\Lie[\frac1\pi] = \Lie(H^\prime)$;
> — as a projector of $\End(M[\frac1\pi])$ it is fixed by $H^\prime$.

and (line 2833) `l` (resp. `l_R`) is the residue field of `O` (resp. of `R`),
`k̃` the algebraic closure of the field of fractions `k̃₀` of `R₀`; then

> Let $\{I_i \mid i\in\{1,\dots,r\}\}$, with $r\in\mathbb N$, be a set of ideals
> of $R$ which are intersections of prime ideals of $R$ of codimension 0. We
> assume that $\cap_{i=1}^{i=r} I_i = 0$ and that the Zariski closure of
> $H^\prime_{R/I_i[\frac1\pi]}$ in $GL(M\otimes R/I_i)$ is a reductive group
> $H_i^\prime$ over $R/I_i$, $\forall i\in\{1,\dots,r\}$.

Overlap paragraph (line 2861):

> Let $R_{12} := R/I_1+I_2$ and let $N$ be its ideal of nilpotent elements. Let
> $n\in\mathbb N$ be such that $N^n=\{0\}$.

Amalgamation paragraph (line 2882):

> From now we forget about $R_0$ and $H_0^\prime$ and just use $IND$ … The ring
> $R/I_i$ is also strictly henselian and so $H^\prime_i$ is a split group. …
> As $H^{\prime\prime}_R$ is smooth and as ${H^\prime_1}_{R_{12}} =
> {H^\prime_2}_{R_{12}}$, the amalgamated sum of $H^\prime_1$ and $H^\prime_2$
> along $H^\prime_{12}$ is a reductive group over $R$ which can be identified …
> with $H^{\prime\prime}_R$.

`AUT^{ss}` (§4.3.6(3)(iii), line 2850): the semisimplification of the connected
component `AUT⁰` of the origin of `Aut(Lie ⊗_R l_R)_red` — over the residue
field `l_R` of `R`.

### 1.3 §4.3.7(3), verbatim (line 2891)

> 3) Let $R_0$ be an integral ring and let $M_{R_0}$ be a free $R_0$-module of
> finite rank. Let $\mathcal K_0$ be the field of fractions of $R_0$ and let
> $G_{\mathcal K_0}$ be a subgroup of $GL(M\otimes\mathcal K_0)$. It is not
> always true (cf. [BT, 3.2.15]) that the Zariski closure $G_{R_0}$ of
> $G_{\mathcal K_0}$ in $GL(M_{R_0})$ is a group subscheme of $GL(M_{R_0})$.
> However, $G_{R_0}$ is a group subscheme of $GL(M_{R_0})$ if it is a flat
> scheme over $R_0$.

This is the quotation already retained in
`HOPF_IDEAL_AND_CLOSED_SUBGROUP_FEASIBILITY.md` §4.0, and it is confirmed
verbatim against the primary file.

### 1.4 §4.3.4–§4.3.5 (lines 2780, 2794): where `π` and `O` come from

> Let $O$ be a discrete valuation ring, let $\pi$ be a uniformizer of it, and
> let $K$ be its field of fractions. … Let $R$ be a faithfully flat integral
> ring over $O$. A free $R$-module $M$ satisfying
> $M[\frac1\pi] = W\otimes_K R[\frac1\pi]$ …
>
> (4.3.5) For any faithfully flat integral ring $R$ over $O$ and for any free
> $R$-module $M$ … the Zariski closure of $H_{R[\frac1\pi]}$ in $GSp(M,\psi)$ is
> a reductive group scheme $H_R$ over $R$.

Two consequences for this audit:

* the letter `K` in the source is the **fraction field of the discrete
  valuation ring `O`**, not of `R` and not of `R₀`.  The formal package's `K`
  therefore also collides with the source's own use of the letter;
* the generic object over any base `B` in this part of the source is `B[1/π]`.
  Over an integral `B` this is a localization sitting strictly between `B` and
  `Frac(B)` in general; over a reducible `B` it is not a field at all.

### 1.5 Other repository evidence inspected

| file | what it contributes | status after this audit |
| --- | --- | --- |
| `HOPF_IDEAL_AND_CLOSED_SUBGROUP_FEASIBILITY.md` §4.0 | the §4.3.7(3) quotation, and the correct statement that Zariski closure need not be a group subscheme, flatness being separate | confirmed verbatim (§1.3) |
| `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md` | component/overlap bases `R/I_i`, `R/(I_i+I_j)`; retraction of "the overlap base is `D.R`" | content confirmed; its §1.1 availability claim superseded (§1.1 here) |
| `VA2_4363_AMALGAMATED_SUM_SOURCE_AUDIT.md` | the amalgamated-sum paragraph | confirmed against line 2882 |
| `AE3_AUTSS_SPECIAL_FIBRE_SOURCE_AUDIT.md` | `AUT^{ss}` over `l_R`, the central isogeny, the "So to end the proof …" paragraph | confirmed against lines 2850, 2880 |
| `SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md` | torsion-free ⇏ flat; the class of bases of §4.3.6(3)/§4.3.7(3)–(5') | confirmed |
| `AE3_FLAT_SCHEMATIC_CLOSURE_TARGET.md` | what the contraction layer proves over a domain | unchanged; the mathematics is fine, the *base* it is applied to is not |
| `SOURCE_LEDGER.md` | archive inventory | §0 already correct; the AE.3 rounds did not use it |

---

## 2. The role table

Evidence classes: `SOURCE_EXACT` (quoted primary text, §1.2–§1.4),
`CHECKED_PARAPHRASE` (recovered from repository audits, not quoted),
`INFERENCE` (standard mathematics not asserted by the source),
`FORMALIZATION_CHOICE` (a decision of this repository).

| mathematical role | source symbol | required ring properties | current Lean carrier | current defect |
| --- | --- | --- | --- | --- |
| integral generic base | `R₀` (§4.3.6(3)); `R₀` (§4.3.7(3)) — `SOURCE_EXACT` | noetherian, **integral**, local, `O`-subalgebra of `R` (so `R₀ → R` injective); in §4.3.7(3) only "integral ring" — `SOURCE_EXACT` | `VasiuAE3ActualSourceData.R₀` with `CommRing`, `IsDomain`, `IsLocalRing`, `IsNoetherianRing` | ring properties are right, but the field is **inert**: no `M₀`, no `H′₀`, no fraction field, no `π`-localization, no injectivity of `strictHenselizationMap`, and nothing downstream consumes `R₀`.  All generic-fibre content was put over `R` instead |
| generic field | `𝒦₀ = Frac(R₀)` (§4.3.7(3)) and `k̃₀ = Frac(R₀)`, `k̃ = \overline{k̃₀}` (§4.3.6(3)) — `SOURCE_EXACT`.  Note: the source's own letter `K` is `Frac(O)` (§4.3.4) — `SOURCE_EXACT` | `Frac(R₀)`, i.e. a fraction field of the **integral** base | `VasiuAE3ActualSourceData.K` with `Field K`, `Algebra R K`, `IsFractionRing R K` | asserts `Frac(R)`, of the wrong ring; over the source's reduced-but-reducible `R` no such field exists, and `[Field K] + IsFractionRing R K` silently forces `IsDomain R`.  Also unrelated to the source's `k̃` (algebraic closure) and colliding with the source's `K = Frac(O)` |
| strict-henselian descent base | `R` (§4.3.6(3)) — `SOURCE_EXACT` | noetherian, **reduced**, faithfully flat over `O`, local, `R = R₀^{sh}` (so strictly henselian: henselian local with separably closed residue field) — `SOURCE_EXACT`; flatness of `R₀ → R` and ind-étaleness are `INFERENCE` | `VasiuAE3ActualSourceData.R` with `CommRing`, **`IsDomain`**, `IsLocalRing`, `IsNoetherianRing`, `HenselianLocalRing`, `IsSepClosed (ResidueField R)`, `IsLocalHom strictHenselizationMap` | `IsDomain R` is **not source-supported and contradicts §4.3.6(3)** (see §4); `IsReduced R` is missing; `O`, `π` and faithful flatness over `O` are absent; the henselization is a bare ring map with no universal property and no injectivity |
| component ideals | `I_i`, `i = 1,…,r` — `SOURCE_EXACT` | ideals of `R`, each an intersection of codimension-0 (= minimal) primes, with `⋂_i I_i = 0`; source also uses that each `R/I_i` is strictly henselian — `SOURCE_EXACT` | `VasiuAE3ActualSourceData.quotientIdeal : Index → Ideal R`; conditions available but unattached in `QuotientBaseGeometry.ComponentIdealFamily` | decorative: no field of the public package requires either source condition, and attaching them under the current `IsDomain R` would force `I_i ∈ {⊥, ⊤}` by `IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top`.  `Index` is an arbitrary `Fintype`, not `{1,…,r}` (`FORMALIZATION_CHOICE`, harmless) |
| component closure | `H′_i` = Zariski closure of `H′_{(R/I_i)[1/π]}` in `GL(M ⊗_R R/I_i)`, reductive over `R/I_i` — `SOURCE_EXACT` | affine group over `R/I_i`; closed subgroup of the base change of the ambient `GL(M)`; reductivity supplied by hypothesis | `VasiuAE3ActualSourceData.LocalReductiveClosureGroup : Index → AffineGroupHopf R` (+ `LocalCoordinateAlgebra i` as `R`-algebras) | wrong base (`R`, not `R/I_i`); independently chosen affine group rather than a closed subgroup of an ambient base change; no closure relation to any generic object.  Classified `STRUCTURALLY_REAL_BUT_WRONG_BASE` already |
| overlap base | `R_{12} := R/I_1+I_2` (and its nilradical `N`, `N^n = 0`) — `SOURCE_EXACT` | quotient of `R` by `I_i + I_j`; **not reduced** in general — this is exactly why the nilpotent-thickening step exists | constructed and available: `QuotientBaseGeometry.overlapBase`, `componentToOverlapLeft/Right`, `overlapBaseComm`, `VasiuAE3ActualSourceData.OverlapBase`; but `AE3ActualPairwiseOverlap.ambientGroup : AffineGroupHopf D.R` | the overlap **base** exists in Lean and is source-exact; the overlap **groups** still live over `D.R`.  The nilpotence data is attached to the wrong ring (`nilradical : Ideal R`), where the source's `R` is reduced |
| global amalgamated group | `H′_R` (equivalently `H″_R`, the split reductive group with `q : H″_R → GL(M)` a closed embedding) — `SOURCE_EXACT` | affine group over `R` obtained as the **amalgamated sum** of `H′_1, H′_2` along `H′_{12}` over `R₁₂`; reductive; closed in `GL(M)` | descent output of `vasiuAE3FiniteAffineAmalgamDiagram` + `AmalgamatedEmbeddingClosureData` (over `D.R`) | base is right; but the amalgamated group's identification with the schematic closure (`amalgamatedGroup_eq_schematicClosure`) is stated over `D.R` using `IsDomain D.R` and `Frac(D.R)`, which the source does not have at this stage.  The source obtains `H′_R` by **amalgamation**, not by contraction from a generic fibre of `R` |
| schematic closure by generic contraction | `G_{R₀}` = Zariski closure of `G_{𝒦₀}` in `GL(M_{R₀})`, §4.3.7(3) — `SOURCE_EXACT`; in §4.3.5/§4.3.6(3) the closures taken are of `H_{B[1/π]}` for `B ∈ {R, R/I_i}` — `SOURCE_EXACT` | §4.3.7(3) form: a domain and its fraction field.  §4.3.5 form: any base `B` and the localization `B[1/π]` (no fraction field needed) | `GenericFibreSubgroupData` (+ `contractedIdeal`, `map_contractedIdeal_eq`, `eq_contractedIdeal_of_flat`) applied via `VasiuAE3ActualSourceData.closureInput` to `R = D.R`, `K = D.K` | the theorem itself is honest and matches §4.3.7(3) **over a domain**; it is applied to the wrong ring.  A second gap: it models `Frac(-)`, whereas §4.3.5/§4.3.6(3) use `-[1/π]` (`INFERENCE` that the two agree — they do not in general) |
| ambient representation | `M` free of finite rank over `R`, `M = M₀ ⊗_{R₀} R`; ambient group `GL(M)` (in §4.3.5, `GSp(M,ψ)`) — `SOURCE_EXACT` | free finite `R`-module obtained by base change from a free finite `R₀`-module; `ψ` a perfect alternating form (§4.3.4) | `M`, `finiteM`, `freeM` over `R`; `AmbientGroup : AffineGroupHopf R` chosen independently | `M` is an actual free finite module (right kind), but its origin as `M₀ ⊗_{R₀} R` is not recorded; `AmbientGroup` is caller-chosen and is not `GL(M)`, nor a base change of an ambient group over `R₀`; `ψ` and `GSp` are absent (`FORMALIZATION_CHOICE`) |
| strict henselization | `R = R₀^{sh}` — `SOURCE_EXACT` | see §3 | `strictHenselizationMap : R₀ →+* R` + `HenselianLocalRing R` + `IsSepClosed (ResidueField R)` + `IsLocalHom` | see §3: no injectivity, no universal property, no flatness, no ind-étaleness, no reducedness |
| nilradical / nilpotent thickening | `N` = ideal of nilpotent elements of `R₁₂`, `N^n = 0` — `SOURCE_EXACT` | nilradical of the **overlap** ring, nilpotent because `R₁₂` is noetherian | `VasiuAE3ActualSourceData.nilradical : Ideal R`, `nilpotenceExponent`, `nilradical_nilpotent` | wrong ring: source's `R` is reduced, so this data on `R` is degenerate; consumed by `AE3FullOverlapEqualityTheorem.apply_theorem`, i.e. the SGA 3 thickening step is fed the nilpotence of the wrong ring.  The field is also a *named* ideal, not `nilradical R₁₂` computed |
| `AUT^{ss}` | semisimplification of `AUT⁰ ⊆ Aut(Lie ⊗_R l_R)_red`, over the residue field `l_R` of `R` — `SOURCE_EXACT` | affine group over the residue field `l_R`; smooth of dimension `= dim H′₀` in case (iii) | `AUTss : Type u` with `Group AUTss` and `autssActionOnProjectorLie` | bare group of points, no base field, no relation to `Lie ⊗_R l_R`; out of scope for this repair (Prompt 7 / Target O) |

---

## 3. Audit of `strictHenselizationMap`

Source text (§1.2): "there is a noetherian, integral, local `O`-subalgebra `R₀`
of `R` such that `R` is the strict henselization of `R₀`".

| property | status | evidence |
| --- | --- | --- |
| `R₀ → R` injective (`R₀` is a **subalgebra** of `R`) | **explicitly source-used** (`SOURCE_EXACT`) | "local `O`-subalgebra `R₀` of `R`" |
| `R` is *the* strict henselization of `R₀` (universal property, not merely "some strictly henselian ring") | **explicitly source-used** (`SOURCE_EXACT`) | same sentence; used again in the amalgamation paragraph ("we are in a local, strictly henselian context") and in "the ring `R/I_i` is also strictly henselian" |
| `R` local | **explicitly source-used** | §1.2 |
| `R` noetherian | **explicitly source-used** | §1.2 |
| `R` **reduced** | **explicitly source-used** | §1.2 — and it is the property the current package contradicts by asserting `IsDomain R` only after also asserting several minimal components |
| `R` faithfully flat over `O` | **explicitly source-used** | §1.2 ("faithfully flat … `O`-algebra"), and §4.3.5 |
| `R₀ → R` flat / faithfully flat | **standard consequence** (`INFERENCE`) | strict henselization is a filtered colimit of étale algebras, hence flat; faithfully flat because local and local homomorphism.  The source never asserts it |
| `R₀ → R` ind-étale / étale-local | **standard consequence** (`INFERENCE`) | not asserted in the source text; used implicitly through "strict henselization" |
| residue field of `R` separably closed | **standard consequence of "strict henselization"** (`INFERENCE`), and used | the source uses `l_R` and passes to algebraically closed `\tilde l_R`; "split group" over `R/I_i` uses strict henselianity |
| `R₀ → R` local homomorphism | **standard consequence** (`INFERENCE`); currently a field | |
| `R` a domain | **not in the source, and incompatible with it** | see §4 |
| `R₀` complete, excellent, or a DVR | **not used** at this point | §4.3.7(5) introduces completions separately |

Not yet formalized, in decreasing order of source weight:

```text
IsReduced R                                   (SOURCE_EXACT, missing)
injectivity of strictHenselizationMap          (SOURCE_EXACT, missing)
the DVR O, its uniformizer π, K = Frac(O)      (SOURCE_EXACT, missing)
faithful flatness of O → R                     (SOURCE_EXACT, missing)
universal property of the strict henselization (SOURCE_EXACT, missing)
flatness / ind-étaleness of R₀ → R             (INFERENCE, missing)
M = M₀ ⊗_{R₀} R                                (SOURCE_EXACT, missing)
H′ = pullback of H′₀                           (SOURCE_EXACT, missing)
```

Nothing above was inferred from the *name* `strictHenselizationMap`; each row is
either quoted or marked as a standard consequence.

---

## 4. Every use of `[IsDomain R]` in the corrected-AE.3 cone

Searched tokens: `domainR`, `IsDomain D.R`, `IsFractionRing D.R`,
`GenericFibreSubgroupData`, `schematicClosureIdeal`, `closureInput`,
`genericIdeal`, `genericIdealRadicality`.

| declaration (file) | why `IsDomain R` is currently needed | mathematical reason | can it use `R₀` instead? | can it use a component base? | artifact of the old contraction implementation? |
| --- | --- | --- | --- | --- | --- |
| `VasiuAE3ActualSourceData.domainR` (`Conditional/VasiuAE3ActualSourceData.lean:90`) + `attribute [instance]` (line 183) | supplies the instance every item below consumes | none — the source says `R` is reduced, not integral | yes: `R₀` is source-integral | n/a | **yes**; it exists only to let the fraction field and contraction machinery typecheck over `R` |
| `VasiuAE3ActualSourceData.fractionRingRK` / `fieldK` (lines 108–111) | `IsFractionRing R K` with `K` a field | a localization of `R` that is a field forces `R` to be a domain: this field **re-derives** `IsDomain R` even if `domainR` is deleted | yes: `K₀ = Frac(R₀)` is source-exact (§4.3.7(3)) | partially: `R/I_i` is reduced, and a domain only when `I_i` is a single minimal prime — the source does not say so | **yes** |
| `VasiuAE3ActualSourceData.closureInput` (line 210) | populates `GenericFibreSubgroupData.domainR` from `D.domainR` | the contraction theorem is stated over a domain (correctly) | yes — this is exactly the §4.3.7(3) setting | only under the extra hypothesis that `I_i` is prime | **yes** |
| `VasiuAE3ActualSourceData.schematicClosureIdeal`, `map_schematicClosureIdeal`, `counit_eq_zero_of_mem_schematicClosureIdeal`, `antipode_mem_schematicClosureIdeal` (lines 228–252) | all go through `closureInput` | as above | yes | see above | **yes** |
| `GenericIdealRadicalityHypothesis` (line 47) and `genericFibreSubgroup_isReduced` (line 64) | `[IsDomain R]`, `[IsFractionRing R K]` in the binder list | the hypothesis is about the **generic-fibre** subgroup, which in the source lives over `R₀[1/π]` (or `𝒦₀`) | **yes — this is where it belongs** | no | partly: the domain binder is inherited from the generic-fibre construction, not needed by radicality itself |
| `VasiuAE3ActualSourceData.genericIdeal` (line 118) | its *type* mentions `AmbientGroup.genericFibre K` | the generic fibre is constructed by `- ⊗_R K` | yes | no | **yes** |
| `AmalgamatedEmbeddingClosureData.domainR`, `fractionRingRK`, `closureInput`, `amalgamatedGroup_eq_schematicClosure` (`Conditional/AffineAmalgamatedGroup.lean:364–450`) | same contraction machinery, one layer down | the closure equality is proved by `eq_contractedIdeal_of_flat`, which needs the localization | yes for the **theorem**; but note the source obtains `H′_R` by amalgamation over `R`, and only relates it to a closure over the integral base | no | **yes** |
| `GenericFibreSubgroupData.domainR` (`Open/FlatSchematicClosureTarget.lean:113`) | the theorem's own hypothesis | genuinely needed: extension–contraction at `R⁰` and torsion-freeness | this structure **is** the integral-base theorem — keep it as is | n/a | **no** — this is honest mathematics and must not be weakened |
| `GenericFibreLocalization.*` (`Concrete/GenericFibreLocalization.lean`) | `[IsFractionRing R K]` throughout | genuine localization mathematics | keep | n/a | **no** |
| `QuotientBaseGeometry.IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top` (`Conditional/AE3QuotientBase.lean:79`) | deliberately assumes `[IsDomain R]` | it is the **audit theorem** proving the conflation is fatal | keep | n/a | **no** |
| `QuotientBaseGeometry.ComponentIdealFamily.bot` (line 109) | degenerate non-vacuity witness over a domain | records the collapse | to be replaced by a genuine reduced-reducible witness (Prompt 2 §6) | n/a | no, but it should be superseded |
| `Audit.TrivialAE3Model.trivialAE3Source` (lines 59–78) and the closure model (line 256) | instantiates `R = R₀ = K = \overline{ℚ}` | the only existing model of the package collapses everything to one algebraically closed field | — | — | **yes**: the model is a witness that the current package can only be satisfied degenerately once several nontrivial components are demanded |

Conclusion of §4: apart from the three declarations marked "no"
(`GenericFibreSubgroupData`, `GenericFibreLocalization`, and the collapse audit
theorem), **every** consumer of `IsDomain R` in the cone is an artifact of
placing the §4.3.7(3) contraction construction on the §4.3.6(3) descent base.

---

## 5. Semantics of the single field `K`

| consumer | what it needs `K` to be |
| --- | --- |
| `closureInput` / `schematicClosureIdeal` / `map_schematicClosureIdeal` | `Frac(R)` |
| `genericIdeal : HopfIdeal K (AmbientGroup.genericFibre K).Coord` | `Frac(R)` |
| `genericIdealRadicality`, `genericFibreSubgroup_isReduced` | `Frac(R)` |
| `AmalgamatedEmbeddingClosureData.K` (separate field, same role) | `Frac(D.R)` |
| `Audit.TrivialAE3Model` | `K = R = R₀ = \overline{ℚ}` |

**Verdict — stated without guessing.**  The current `K` is *not* semantically
overloaded across its consumers: every consumer uses it as `Frac(R)`, and the
`IsFractionRing R K` field pins that reading.  The defect is not ambiguity but
**uniform misassignment**:

```text
K is uniformly Frac(R), and Frac(R) is not a source object of §4.3.6(3);
the source objects it is standing in for are
  𝒦₀ = Frac(R₀)      (§4.3.7(3), the Zariski-closure remark), and
  R[1/π], R₀[1/π], (R/I_i)[1/π]   (§4.3.4–§4.3.6(3), the actual generic fibres),
while the source's own letter K denotes Frac(O).
```

It is neither a component fraction field nor a total quotient ring in the
current code, and no consumer treats it as one.

---

## 6. Secondary findings recorded for Prompt 1

1. **`π`-localization layer is missing entirely.**  `O`, `π`, `K = Frac(O)`,
   `W`, `ψ`, `GSp(M,ψ)` are absent.  The repository models "generic fibre" by
   `- ⊗_R Frac(R)`.  Over the integral `R₀` this is a *different* localization
   from `R₀[1/π]`, and over `R` or `R/I_i` the source object `B[1/π]` exists
   while `Frac(B)` (as a field) does not.
2. **`nilradical`/`nilpotenceExponent` are on `R`, not on `R₁₂`.**
3. **`AmbientGroup` is caller-chosen**, not `GL(M)` and not a base change from
   `R₀`; `M`'s origin as `M₀ ⊗_{R₀} R` is unrecorded.
4. **`Index` vs `{1,…,r}`**: harmless `FORMALIZATION_CHOICE`.
5. **`R/I_i` strictly henselian** is used by the source (to split `H′_i`); it is
   a consequence of `R` strictly henselian, and is currently unformalized.

---

## 7. Stop rule — route selection

**Route A is selected.**

```text
R₀ is the integral generic base with K₀ = Frac(R₀);
R is a later reduced strict-henselian base;
the current generic-contraction closure machinery must move to R₀.
```

Justification, entirely from `SOURCE_EXACT` text:

* §4.3.7(3) is *literally* the integral-base contraction setting: `R₀` integral,
  `𝒦₀ = Frac(R₀)`, generic subgroup `G_{𝒦₀} ⊆ GL(M ⊗ 𝒦₀)`, Zariski closure
  `G_{R₀} ⊆ GL(M_{R₀})`, flatness as a separate requirement.  The existing
  `GenericFibreSubgroupData` / `FlatSchematicClosureTarget` /
  `GenericFibreLocalization` layer is a faithful model of exactly this, and only
  its **base** is wrong.
* §4.3.6(3) makes `R` noetherian, **reduced**, faithfully flat, local, and the
  strict henselization of `R₀`, and immediately equips it with several
  codimension-zero components `I_i` with `⋂ I_i = 0`.  With `r ≥ 2` and the
  `I_i` proper and distinct, `R` is *not* a domain.
* Hence the two libraries must be kept and re-based, not merged: the integral
  contraction theory belongs to `R₀`, the component/overlap geometry to `R`.

Routes not selected, with reasons:

* **Route B** (componentwise integral bases) — rejected: the source does not
  say `I_i` is prime, only that it is an *intersection* of codimension-zero
  primes, so `R/I_i` is reduced but need not be a domain; and the generic
  subgroup `H′₀` is introduced once, over `R₀`, before the `I_i` appear.
* **Route C** (total ring of fractions / multi-generic point) — rejected as the
  *primary* architecture: no total quotient ring occurs in the source text.  The
  source's several generic points enter only through the closures of
  `H′_{(R/I_i)[1/π]}`, i.e. through `π`-localization of the component bases,
  which Route A plus the §6.1 rider covers.
* **Route D** — not applicable: the primary passage is now in the repository and
  quoted in §1.

**Rider for Prompt 1 (binding).**  Route A must be implemented so that it does
not *entrench* `Frac(-)` as the meaning of "generic fibre".  Either
(i) keep `K₀ = Frac(R₀)` and document the `Frac` vs `[1/π]` gap as a separate,
named source-fidelity item, or (ii) introduce the `O`, `π` layer and define the
generic objects as localizations away from `π`.  Option (i) is the minimal
Route-A step and matches §4.3.7(3) verbatim; option (ii) is the fully faithful
target.  **Do not** claim §4.3.6(3) generic-fibre fidelity under option (i).

---

## 8. Documentation updated in this round

* `GLOBAL_SOURCE_TYPE_CENSUS.md` — new subsection recording the `R₀`/`R`/`K`
  role issue and the classification of the affected fields.
* `PROJECT_STATUS.md` — the "missing primary text" caveat corrected for
  `arXiv-math0307098v1`, and the new open defect listed.
* `POST_PUBLIC_AE3_HOSTILE_AUDIT.md` — new priority entry for the role
  conflation, placed ahead of the local/overlap rebase.

No public Lean structure was edited.
