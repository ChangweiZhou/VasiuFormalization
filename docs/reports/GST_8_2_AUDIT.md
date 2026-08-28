# `GST` §§8.2.2–8.2.4 — line-by-line dependency audit

Source: A. Vasiu, *Generalized Serre–Tate Ordinary Theory*
(`arXiv:math/0208216v4`), decompressed to `GST_src/ST.tex`.  §8.2 is page 151.
This audit extracts the **actual dependency chain** (protocol Section 4), sentence
by sentence, for the proofs of Proposition 8.2.2, Corollary 8.2.3 and §8.2.4.

Classification legend (protocol Section 4):
`C0` characteristic-zero Shimura theory · `CC` connected-component calculation ·
`ST` generalized Serre–Tate theory · `OD` ordinary-locus density ·
`CL` canonical lifting · `NI` normalization/integrality ·
`LK` local Kummer ramification · `PU` purity of branch locus ·
`FE` finite étale descent · `EP` extension property · `SM` smoothness ·
`DH` passage to the remaining `D_l^ℍ` cases.

Lean-status legend: `V` verified in `RequestProject.Verified`; `C` conditional
input; `O` open (unformalized); `—` char-0 / group-theoretic background outside
the mixed-characteristic target.

## Proposition 8.2.2 (ST.tex 2883–2885)

> *The image `Im(𝒩₁(W(𝔽)) → 𝒩(𝔽))` is Zariski dense in `𝒩_{k(v)}`.*

| # | Source sentence (paraphrase) | Formal assertion | Cited input | Class | Lean status |
|---|------------------------------|------------------|-------------|-------|-------------|
| 1 | Suffices: every Sh-canonical lift `z ∈ 𝒩(W(𝔽))` lies in `Im(𝒩₁(W(𝔽))→𝒩(W(𝔽)))`. | density of `𝓞` reduces to lifting each canonical lift | **Theorem 1.6.1** (Zariski density) | OD | O (`Open.ordinaryLifts_dense_8_2_2`) |
| 2 | Fix an `O_{(v)}`-embedding `e:B(𝔽)↪ℂ`. | base-change to ℂ | — | C0 | — |
| 3 | Let `T₃` = Mumford–Tate group of `z*(𝓐)_ℂ`. | definition of `T₃` | — | C0 | — |
| 4 | `z*(𝓐)_ℂ` has CM, so `T₃` is a torus. | CM ⇒ MT group is a torus | **Theorem 1.6.3(a)** | CL | O |
| 5 | `h₃` defines the Hodge ℚ-structure on Betti (co)homology. | Hodge structure of the CM abelian variety | — | C0 | — |
| 6 | Identify `(T₃,{h₃})` with a special pair of `(G_ℚ,X)`. | special-pair embedding | — | C0 | — |
| 7 | `T₂` := inverse image of `T₃` in `G_{1,ℚ}`. | group-theoretic pullback | — | CC | — |
| 8 | `X ≅ X₁` gives a unique `h₂∈X₁ ↦ h₃`; `h₂` factors through `T_{2,ℝ}`. | lift of the Hodge cocharacter | `[Mi1, Lem. 4.12]` | C0 | — |
| 9 | `Sh(G_ℚ,X)/H_p(ℂ)=G_{ℤ_{(p)}}(ℤ_{(p)})∖(X×G_ℚ(𝔸_f^{(p)}))`. | complex-points description | §1.5.1 | C0 | — |
| 10 | `G_{1,ℚ}(𝔸_f^{(p)}) ↠ G_ℚ(𝔸_f^{(p)})`; up to translation `z_E ∈ Sh(T₃,{h₃})/T_{3,p}(B(𝔽))`. | reduce to the toric sub-Shimura variety | — | CC | — |
| 11 | `T_{1,ℚ_p}` unramified ⇒ `T_{1,ℚ}` extends to a torus `T_{1,ℤ_{(p)}}`. | integral model of the kernel torus | `[Va3, Lem. 3.1.3]` | NI | O |
| 12 | `T_{1,ℤ_{(p)}}` splits over a Galois cover; `E(T₁,{h₁})` unramified above `p`. | reflex field unramified at `p` | — | CC | — |
| 13 | `E(T₂,{h₂})` = composite of `E(T₁)`, `E(T₃)`; unramified above `p`-primes of `E(T₃)`. | reflex-field composite | — | CC | — |
| 14 | Hence `z_E ∈ Sh(T₃,{h₃})_{E(T₂)}/T_{3,p}(B(𝔽))`. | base to `E(T₂)` | — | C0 | — |
| 15 | Composite `Sh(T₂)/T_{2,p}→Sh(T₃)_{E(T₂)}/T_{3,p}→Sh(G_{1,ℚ},X₁)_{E(T₂)}/H_{2,p}` lifts `z_E` to a `B(𝔽)`-point of `𝒩₁`. | **existence of a point on the normalized cover** | **Lemma 8.2.1** | CL/CC | O |
| 16 | Therefore `z ∈ Im(𝒩₁(W(𝔽))→𝒩(W(𝔽)))`. | conclusion (density) | — | OD | O |

## Corollary 8.2.3 (ST.tex 2887–2891)

> *`p ≥ 3`, `o=|Z(G^sc)|` a power of `2` ⇒ `𝒩₁` is an integral canonical model.*

| # | Source sentence (paraphrase) | Formal assertion | Cited input | Class | Lean status |
|---|------------------------------|------------------|-------------|-------|-------------|
| 1 | Each component of `𝒩_{1,ℂ}` is a pro-finite Galois cover of a component of `𝒩_ℂ`, Galois group `2^m`-torsion. | complex-analytic covering structure | `[Va3, Rm. 6.2.3.1]`, `o` a power of `2` | CC | — |
| 2 | `𝒩_{1,ℂ} ↠ 𝒩_ℂ`. | surjectivity | `[Mi1, Lem. 4.13]` | CC | — |
| 3 | Components permuted transitively by `G_{1,ℚ}(𝔸_f^{(p)})`; `𝒩_{1,B(𝔽)}` **has `B(𝔽)`-points**. | **existence of points on the normalized cover** | `[Va3, Lem. 3.3.2]`, **Prop. 8.2.2** | CC/OD | C/O |
| 4 | Each component of `𝒩_{1,B(𝔽)}` is geometrically connected, a pro-finite Galois cover of a component of `𝒩_{B(𝔽)}`. | descent of connectedness | — | CC | — |
| 5 | `[Va3, proof of Lem. 6.8.1]`: no finite `W(𝔽)`-monomorphism `W(𝔽)[[x₁,…,x_d]]↪E₁` becomes an étale cover of degree `2` after inverting `p`. | **local Kummer/ramification obstruction** | `[Va3, Lem. 6.8.1]` | LK | **V** (`Verified.local_kummer_going_up` and the §6.8.1 valuation core) |
| 6 | Hence `𝒩₁→𝒩` is a **pro-étale cover above every `W(𝔽)`-point in `Im(...)`** (local unramifiedness at the dense set). | étale above the dense lifted locus | sentences 3,5 | LK/FE | **V** at finite level (`Verified.etale_everywhere_of_dense_kummer_lifts` discharges "étale above the dense set" from the Kummer module) |
| 7 | **By classical purity `[Gr2, Exp. X, Thm. 3.4(i)]` and Prop. 8.2.2, `𝒩₁` is a pro-étale cover of `𝒩`.** | **purity + density ⇒ étale everywhere** | **`[Gr2, X.3.4(i)]`**, **Prop. 8.2.2** | PU/OD/FE | **V** (elimination) with **C** purity: `Verified.etaleAt_of_dense_etaleLocus` — density proved, purity structured (`FiniteCoverPurityData`) |
| 8 | `𝒩` regular formally smooth (Def. 1.5.3) ⇒ `𝒩₁` regular formally smooth. | transfer of regularity/smoothness along a pro-étale cover | Definition 1.5.3 | SM | C |
| 9 | Finite-level: `𝒩/H^{(p)}` finite type; `𝒩₁/H₁^{(p)}` = normalization; `𝒩₁/H₁^{(p)} → 𝒩/H^{(p)}` étale; `𝒩₁/H₁^{(p)}` smooth of finite type; extension property `[Va3, Rm. 3.2.3.1 5)]`; so `𝒩₁` is an ICM. | finite-level étale quotients + smoothness + EP ⇒ ICM | `[Va3, proof of Prop. 3.4.1]`, `[Va3, Rm. 3.2.3.1 5)]` | FE/SM/EP | C |

## §8.2.4 Applications to `[Va3]` (ST.tex 2893–2897)

| # | Source sentence (paraphrase) | Formal assertion | Cited input | Class | Lean status |
|---|------------------------------|------------------|-------------|-------|-------------|
| 1 | Assume `p ≥ 3`, `o` a power of `2` (holds for `A_{2ⁿ-1},B_n,C_n,D_n^ℝ,D_n^ℍ`). | scope of applicability | — | DH | O |
| 2 | Take `(G_{2,ℚ},X₂)→(G_ℚ,X)` with `G_{2,ℚ}^der→G_ℚ^der` an isogeny, `G_{2,ℚ_p}` unramified, hyperspecial `H_{2p}↦H_p`; choose `G_{1,ℚ}^der=G_{2,ℚ}^der`. | isogeny/normalization setup | `[Va3, Rm. 3.2.7 10)]` | NI/DH | O |
| 3 | Claim: normalization of `𝒩_{O_{(v₂)}}` in `Sh(G_{2,ℚ},X₂)/H_{2p}` is (i) a pro-étale cover of an open-closed subscheme and (ii) an ICM of `(G_{2,ℚ},X₂,H_{2p},v₂)`. | globalized pro-étale + ICM | proof of `[Va3, Lem. 6.2.3]` / `[Va6, Prop. 2.4.3]` | FE/EP/DH | C/O |
| 4 | This proves `[Va3, Thm. 6.1.2*]` for those types; completes existence for `D_n^ℍ` (`n≥4`) at `p≥5`. | conclusion for the remaining cases | `[Va3, §§1.4, 6.1.2.1, 6.4.2, 6.8.0]` | DH | O |

## The eight explicit uses (protocol Section 4)

| Vasiu uses… | Where (this audit) | Lean status |
|-------------|--------------------|-------------|
| 1. density of canonical lifts | Prop. 8.2.2 #1,#16 (Thm 1.6.1); Cor. 8.2.3 #3,#7 (Prop 8.2.2) | O supplier (`Open.ordinaryLifts_dense_8_2_2`); **V** consumer (`etale_everywhere_of_dense_kummer_lifts` takes a `Dense` hypothesis) |
| 2. complex multiplication of canonical lifts | Prop. 8.2.2 #4 (Thm 1.6.3(a)) | O |
| 3. lifting between toric Shimura varieties | Prop. 8.2.2 #15 (Lemma 8.2.1) | O |
| 4. existence of points on the normalized cover | Prop. 8.2.2 #15–16; Cor. 8.2.3 #3 | O |
| 5. local unramifiedness | Cor. 8.2.3 #5–6 (`[Va3, Lem. 6.8.1]`) | **V** (`Verified.local_kummer_going_up`) |
| 6. purity | Cor. 8.2.3 #7 (`[Gr2, X.3.4(i)]`) | **C** (structured input `FiniteCoverPurityData.purity_component`) |
| 7. pro-étaleness | Cor. 8.2.3 #6,#7,#9; §8.2.4 #3 | **V** finite level (`etaleAt_of_dense_etaleLocus`); **O** inverse-limit globalization |
| 8. smoothness and the extension property | Cor. 8.2.3 #8,#9; §8.2.4 #3 | C |

## Where the verified work sits in the chain

The **only** step of the Cor. 8.2.3 proof that is now a *proved geometric theorem*
rather than a cited black box is #7 — *purity + density ⇒ étale everywhere* — at
finite level, with the **density–branch-locus elimination fully formalized** and
**purity as a structured input**.  Its dense-étale hypothesis is discharged, over
the dense set, by the verified local Kummer module (#5).  Everything classified
`C0`/`CC` is characteristic-zero / connected-component background feeding the
density supplier (Prop. 8.2.2, still `O`); the `SM`/`EP` and inverse-limit
`FE` steps remain conditional.

Current incremental progress: `GSTTorusLiftData` now proves that the named
reciprocity lift has a right inverse, hence is injective, and that the return
map is surjective. This is a formal consequence of the supplied lift data; the
torus/class-field construction remains an external GST supplier obligation.
`GSTCanonicalLiftDensityData` now also exposes the assembled pointwise witness
from an ordinary special-fibre point to an upper-normalization Witt point, and
the density theorem consumes that witness rather than asserting density as a
field. The canonical-lift witness is now factored as its own theorem, so the
CM/torus/normalization chain is visible independently of ordinary-locus
density.
