# External audit (Gemini), supplied by the user — reproduced verbatim

Provenance: pasted by the user on 2026-11-28. Model output; not independently
verified except for the spot checks recorded in `STAGE2_REVIEW.md`. Local
`file:///Users/...` links were replaced by repository-relative paths; the text
is otherwise unchanged.

---

# Hostile Mathematical Audit of Vasiu's Source Papers (`Va3_2003.tex` & `GST_src/ST.tex`)

**Scope:** Adversarial line-by-line mathematical audit of Vasiu's source papers ([Va3_2003.tex](../../Va3_src/Va3_2003.tex), [ST.tex](../../GST_src/ST.tex), and companion [Vasiu_integral_models_streamlined.tex](../../Vasiu_integral_models_streamlined.tex)), starting from Claude's stage-1 spine/chunk plan ([SPINE.md](SPINE.md), [CHUNKS.md](CHUNKS.md)) and prior stage-2 audits ([VA3-7.md](stage2/VA3-7.md), [ST-1.md](stage2/ST-1.md), [ST-2.md](stage2/ST-2.md)).

**Coverage achieved (16 / 16 chunks — 100% COMPLETE):**
- **Prior (Claude):** `VA3-7` (P1), `ST-1` (P1), `ST-2` (P2).
- **This audit (13 parallel tracks):** `VA3-1` (P1), `VA3-2` (P1), `VA3-3` (P1), `VA3-6` (P1), `ST-8` (P1), `VA3-4` (P2), `VA3-5` (P2), `ST-5` (P2), `ST-6` (P2), `ST-7` (P2), `ST-3` (P3), `ST-4` (P3), `ST-9` (P3).
- **Remaining unchecked:** **None (0 / 16).** Every main-text section of both `Va3_2003.tex` and `GST_src/ST.tex` has now been audited.

---

## 1. Executive Verdict: Is the Source Paper Largely Correct?

> [!IMPORTANT]
> **Short answer: YES — the main theorems and core proof architecture of both `Va3_2003` and `GST` are mathematically sound and repairable, with NO fatal structural collapse or circularity.**
> However, the texts are **not** locally error-free: they contain **~15 genuine mathematical errors** (several with explicit counterexamples) and **~15 substantive proof gaps** across auxiliary lemmas, boundary cases, and intermediate steps. Every load-bearing gap on the main spine (`Va3 5.1`, `3.2.4`, `6.2.2`, `6.2.3`, `6.4.1*`, `GST 1.6.1`, `1.6.2`, `6.2.4`, `8.2.3`, `8.2.4`) has an explicit, clean mathematical repair — **except** for two genuinely unproved/broken non-load-bearing claims (`3.2.3.1 6)` pro-étale EP descent, `3.2.3.2 b) ii)` / `3.2.12 Fact` small-contraction claim, and the $|C|=p$ case of `3.4.5.1`).

### Status of the Main Theorems on the Spine

| Main Theorem | Source Verdict | Load-Bearing Caveats & Repairs Needed |
|---|---|---|
| **Va3 3.2.4** (Uniqueness of ICMs, $p>2$) | **SOUND** (cond. on 3.2.17 fix) | Needs smooth toroidal compactification + Serre–Tate in `3.2.17` Step B2 (Vasiu's 2004 Michigan repair). Does **not** use S1 (`3.2.3.1 6)`). |
| **Va3 5.1 & 5.7.1** (Hodge-type ICM) | **SOUND & REPAIRABLE** | $p>2$ / $p\ge 5$, $\deg \le 2(p-2)$, and local deformation/formal smoothness (`5.4–5.5`) are airtight. Five repairable proof slips in `5.2–5.3` (Principle B horizontality & $B^{2n}$, $G^1_K$-torsor, non-Noetherian algebraization via $\mathcal{M}_N$, Henselianity of $\widetilde{R}e$). |
| **Va3 6.2.2** (Going down along covers) | **SOUND & REPAIRABLE** | S1 is **not** used. `6.2.2 a)` is solid. `6.2.2 b)` Step F needs $p \ge 5$ (or PEL degree-2 remark for $p=3$) and reduction to simply connected PEL cover when $G_2^{\mathrm{der}}$ is not simply connected. |
| **Va3 6.2.3** (Transfer for equal $G^{\mathrm{der}}$) | **REPAIRABLE (2 defects)** | S1 is **not** used. **Needs repair for:** (1) false $\mathcal{C}'_p \subset \mathrm{Sh}_p(G_1,X_1,H_1)$ over $E(G_1,X_1)_{(p)}$ when $f$ has a toric kernel (fix: descend from $O_{(v_2)}^{\mathrm{sh}}$); (2) missing quasi-projectivity hypothesis S2 (satisfied in all §6 apps). |
| **Va3 6.4.1*** (Preabelian ICM, $p\ge 5$) | **CONDITIONAL (closed by GST 8.2.4)** | Unconditional in `Va3` only for abelian type. Mis-cites `6.2.2 b)` (needs `6.2.2 a)`) and `3.2.2 4)` (redundant; use `6.2.2` B–D). Compact & non-compact $D_n^{\mathbb{H}}$ cases are **both** closed by `GST 8.2.4`. |
| **GST 6.2.4, 1.6.1, 1.6.2** (Deformation, density, canonical lifts) | **SOUND & REPAIRABLE** | Claude's `ST-1` Flags 1 & 2 (no integral iso in §6.3; surjectivity of $R_1 \twoheadrightarrow R$ in `6.2.7`) are **verified sound**. Needs: (1) $\widehat{R^{PD}}$ completion fix in `§6.4.2` (`ST-6-F1`); (2) crystal-property proof of `6.2.4` for $p=2$ (`ST-6-F2`). |
| **GST 8.2.3 & 8.2.4** (ICM of $\mathcal{N}_1$; $D_n^{\mathbb{H}}$ completion) | **SOUND & NON-CIRCULAR** | `ST-1` circularity flag with `1.5.5(a)` is **CLEARED** (`8.1.9`/`8.2` use Va3 §§6.5–6.6.5, not `1.5.5(a)`). Core 2-group + `6.8.1` + purity argument in `8.2.3` is rigorous; `8.2.4` also closes the compact $D_n^{\mathbb{H}}$ gap (`VA3-7-F2`). Needs repairs in `8.2.1` (Chevalley congruence subgroup) and `8.2.2` (inertia cocycle). |

---

## 2. Master Register of Genuine Errors (with Counterexamples)

These statements are **literally false as printed** in the source TeX:

| ID | Location | Statement / Claim | Counterexample / Failure Mode | Spine Impact |
|---|---|---|---|---|
| **VA3-2-F1 (S1)** | Va3_2003.tex:1653–1654 | **3.2.3.1 6):** Pro-étale descent of EP, QEP, WEP, SEP. *(Also copied in Vasiu_integral_models_streamlined.tex:380–393.)* | Siegel ICM $\mathcal{M} \to \mathcal{A}_{1,1,N}$ with Tate curve $E_{p^N}$ over $\mathbb{Q}_p(\zeta_N)$: fails all four properties. | **NOT load-bearing** in `3.2.4`, `6.2.2`, `6.2.3`, `6.4.1*`, or `8.2.3`. |
| **VA3-2-F2** | Va3_2003.tex:1684–1688 | **3.2.3.2 b) ii)** (and **3.2.12 Fact**, **3.2.15**): Proper birational $q:\mathcal{C}\to Z$ (smooth to normal) that is an iso in codim 1 is an iso. | Small resolution blowing up $(x,u)$ in $Z = \mathrm{Spec}(O[x,y,u]/(xy - u(u-\pi)))$: smooth $\mathcal{C}$, proper birational, iso in codim 1, not finite. | Breaks `3.2.3.2 b) ii)` and `3.2.12 Fact`; not load-bearing for `5.1`/`6.2.2`/`6.4.1*`/`8.2.3`. |
| **VA3-6-F1** | Va3_2003.tex:4712 | **6.2.3** (Proof, ¶2, Sent. 6): $\mathcal{C}'_p \subset \mathrm{Sh}_p(G_1,X_1,H_1)$ exists as an open-closed subscheme over $E(G_1,X_1)_{(p)}$. | $G_1 = G_2 \times \mathrm{Res}_{K/\mathbb{Q}}\mathbb{G}_m \to G_2$: every component over $K$ is an infinite pro-étale cover of $\mathcal{C}_K$. | **Affects `6.2.3`**, cleanly **repairable** via $O_{(v_2)}^{\mathrm{sh}}$-descent. |
| **ST-6-F1** | ST.tex:2507 | **§6.4.2** (used in **6.4.6(a)**): For $p \ge 3$, $\mathfrak{F}_0 : \mathrm{Spec}(R^{PD}) \to \mathrm{Spec}(R_0^{PD})$ is an isomorphism. | Ordinary elliptic curve ($d=1$, $w \mapsto \log(1+t)$): $t \notin \mathrm{Im}(\mathfrak{F}_0^* \bmod p) \subset k\langle t\rangle$. | **Affects `6.4.6(a)`**, cleanly **repairable** via $\mathfrak{I}^{[\cdot]}$-adic completions $\widehat{R^{PD}}, \widehat{R_0^{PD}}$. |
| **ST-8-F4** | ST.tex:2885 | **8.2.2:** Invents nonexistent $(T_1,\{h_1\})$ and claims $E(T_2,\{h_2\}) = E(T_1,\{h_1\})\cdot E(T_3,\{h_3\})$. | Nonsensical when $1 \to T_1 \to T_2 \to T_3 \to 1$ does not split over $\mathbb{Q}$. | **Affects `8.2.2`**, cleanly **repairable** via inertia cocycle $I_w \to X_*(T_1) \cong \mathbb{Z}^r$. |
| **VA3-5-F7** | Va3_2003.tex:4418–4430 | **5.7.2.1 & 5.7.3:** $\delta_0 \in \mathbb{Z}[1/B(G_0)]^\times$ and perfection of $\mathcal{K},\mathcal{T} \iff p \nmid B\prod A$. | Type $A_6$ on $\bigwedge^3_E V$ at $p=5$: $B(A_6)=42$, $A=1$, yet $\mathcal{T} = 10\,\mathrm{Tr}_V \equiv 0 \pmod 5$. | Local to `5.7.2.1`/`5.7.3`/`5.8.4` (not used in `5.1`, `5.7.1`, or `§6`). |
| **VA3-5-F8** | Va3_2003.tex:4487–4497 | **5.8.4:** $p \ge \max(5, 2l, \frac{\dim W}{2l N}) \implies$ very good embedding. | (1) Boundary: $G\mathrm{Sp}_{2l}$ on $(\mathbb{Q}^{2l})^{\oplus p}$ ($A=p$). (2) Strict: $A_5$ on $V \oplus \bigwedge^2 V \oplus \bigwedge^3 V$ at $p=11$ ($\mathcal{T}=22\,\mathrm{Tr}_V \equiv 0 \pmod{11}$). | Local to `5.8.4` (does not break `5.8.6` or `§6`). |
| **VA3-5-F1/F2** | Va3_2003.tex:3750–3798 | **5.2.16 Principle B** & **5.2.15:** Omits $\nabla(v_{dR})=0$; embeds $R^1(B/Y)^{\otimes 2n}$ into $R^{2n}(B^n/Y)$. | Non-constant $f \cdot v_{dR}^0$ on $E \times \mathbb{A}^1$ breaks 5.2.16; Künneth needs $B^{2n}$, not $B^n$. | Immediately fixable; Hodge cycles in `5.2.15` are horizontal. |
| **VA3-3-F1** | Va3_2003.tex:2099–2157 | **3.4.1:** Normalization of closure in *any* normal integral model $\mathcal{M}_1$ is faithfully flat. | Ordinary locus $\mathcal{M}_1$ + supersingular CM point $\implies$ empty special fiber. | Safe in all downstream EP applications (`3.4.4`, `8.2.3`). |
| **VA3-2-F4/F6** | Va3_2003.tex:1651, 2015 | **3.2.3.1 5')** (omits separatedness); **3.2.15** ($\mathcal{M} \hookrightarrow \mathcal{M}_1$ claimed *open* closed). | Doubled closed point on $\mathrm{Spec}(\mathbb{Z}_p)$; $\mathrm{GL}_2 \hookrightarrow \mathrm{GL}_2 \times \mathbb{G}_m$ (single point in Cantor set $\widehat{\mathbb{Z}}^{(p)\times}$). | Local (separated in apps; open-closed only at finite level). |
| **VA3-1-F1/F3/F4/F7** | Va3_2003.tex:561, 727, 1092, 1282 | **Thm 3*** (omits smoothness of $H_{\mathcal{S}}\times H^{\mathcal{S}}$); **2.3** ($K_\infty$ max compact in $G(\mathbb{R})$); **3.1.2.1 a)** (omits $G_{1k}$ connected); **3.1.4** ($G,T$ for $G^{\mathrm{der}},T$). | $\mathrm{GL}_2^2$ $A_1$-singularity; $\mathrm{PGL}_2(\mathbb{R})$; ramified anisotropic torus Néron model over $W(k)$. | Local (`6.4.4*` has smoothness; apps of `3.1.2.1 a)` have $G_1$ reductive or $k=\bar k$). |
| **ST-8-F1/F2** | ST.tex:2822–2832 | **8.1.5 Cases A & B:** False $\mathcal{H}_2 = g\mathcal{H}_1 g^{-1}$ and wrong ambient group for $T_1^{\mathrm{crys}}$. | $g \in G_{1,V}(K)$ does not normalize $G_V(K)$; $T_1^{\mathrm{crys}} \not\subset G_V$. | Local to `8.1.5`; cleanly repairable inside $G_{1,V}$. |
| **VA3-6-F7** | Va3_2003.tex:4813–4815 | **6.2.7 Ex. 2:** Claimed regular and étale over $K_0$. | Wrong discriminant sign; singular at $(p,y,x-1)$. | Zero (illustrative example only). |
| **VA3-4-F1** | Va3_2003.tex:3176–3197 | **4.3.11 (PEL at $p=2$):** Claims $2p \nmid \dim V \iff \mathrm{Tr}$ perfect on $\mathrm{Lie}(G\mathrm{Sp}_{2g})$ (and fallback to $\mathrm{Sp}_{2g}$). | At $p=2$, $\mathrm{Tr}$ is degenerate mod 2 on $\mathrm{Lie}(G\mathrm{Sp}_{2g})$ and $\mathrm{Lie}(\mathrm{Sp}_{2g})$ for every $g \ge 2$ (e.g. $\dim V = 6$). | Zero for §5–§6 ($p \ge 5$). |
| **ST-7-F1/F3** | ST.tex:2728–2733 | **7.4.1 ($\mathcal{N}^{\mathcal{O}}$ locally closed):** Misquotes `6.5.3(a)` for $C_\pi^{\mathrm{big}} \le \mathbf{GL}_{\tilde M_0[1/p]}$; omits saturation $f^{-1}(f(\mathcal{N}^{\mathcal{O}})) = \mathcal{N}^{\mathcal{O}}$. | Fails whenever $A_{\mathbb{F}}$ has a supersingular factor ($C_\pi^{\mathrm{big}}$ contains $\mathbf{GL}_2$, whose center cannot contain $\tilde\mu_i$). | Zero for §8 (`7.4.1` unused in Ch. 8). |
| **ST-7-F2** | ST.tex:2700, 2718 | **7.3.3 ($p$-rank formula):** Writes exponent $q$ instead of $q_0 = q/2$ when $q = 2q_0$. | Gives $\frac{2}{3} \notin \mathbb{Z}$ for $m=1, q_0=1, n=1$ (actual $p$-rank is $2$). | Zero (example). |
| **ST-5-F1–F4** | ST.tex:1953, 1974, 2110–2138 | **§5 Formal Lie groups (`5.1.3`, `5.2.1(iv)`, `5.3.4`, `5.3.6`):** `5.3.4` omits $[x_1,x_2]=1$ when $[\mathfrak{u}_{j_1}^-,\mathfrak{u}_{j_2}^-]=0$ (free product!) & type-2 group laws; `5.2.1(iv)` fails for $(e,p)=(3,2), j=s_3$; `5.1.3` false trivial-kernel claim; `5.3.6` drops $+C_{5,4}(x_5,y_4)$. | Explicit counterexamples in §5 (e.g. $A_2$ with $\mathcal{M}=\{1\}$ gives free product; $G = \mathbf{GL}_2 \times \mathbb{G}_m^2$). | Zero for §6–§8 (and negligible for §9: only unproved remark `9.8.7(f)` mentions $\mathcal{F}_2$). |
| **ST-3-F1–F3** | ST.tex:1370, 1575–1579, 1636 | **§3.4–3.5 (`3.4.4`, `3.5.2` Case 2, `3.5.4` Step 3):** `3.4.4` defines $l_{i+sn}:=(\varphi^{(e)})^{sn}(l_i)$ (wrong for $e>1$; should be $l_i$); `3.5.2` Case 2 has wrong dim formulas & misses a max-dim family; `3.5.4` Step 3 equality-case proof has 3 errors ($D_4$ counterexamples). | Explicit $A_2$ ($e=2$) and $D_4$ counterexamples. | Local to proofs; all exported statements (`3.3(a)`, `3.5.2`, `3.5.4`) are **true** and cleanly repairable. |
| **ST-4-F1–F3, F7** | ST.tex:1656, 1763, 1855, 1871 | **§3.6–4.2 (`3.6.2`, `3.8.4`, `4.1.7`, `4.2`):** `3.6.2` falsely claims $(\cap_{x\in\tilde{\mathcal{E}}}\overline{P}_x)(k) \le \overline{P}_{\eta_1}(k)$; `3.8.4` (`1.4.2`) Weyl element $w$ fails for $n$ even, $|I_1|$ odd ($\mathrm{GL}_4^4$ counterexample); `4.2` (`1.4.4(b)⇒1.4.1(a)`) swaps `+` vs `-` parabolic/unipotent radical & omits $\varphi$-invariance; `4.1.7` confuses $\mathrm{Aut}(M,\varphi)$ with $\mathrm{Aut}(M,\varphi,G)$. | Explicit $A_3$, $\mathrm{GL}_4^4$, and $\mathrm{GSp}$ counterexamples. | Local to proofs; **Theorems `1.4.1–1.4.5` are ALL true in full generality** (incl. $p=2$, all Lie types). |
| **ST-9-F1–F2** | ST.tex:2925, 2942–2943, 3309 | **§9 (`9.1.1`, Ch. 9 intro, `9.7.1`):** `9.1.1` falsely claims $(2) \subset W_2(k)$ has a nilpotent PD structure for $p=2$; Ch. 9 intro & `9.7.1` parenthetical repeat `ST-6-F1`. | $v_2(2^{2^k}/(2^k)!) = 1 \not\equiv 0 \pmod 4$. | Local (`9.1.1` true via Tate's theorem; all main Ch. 9 proofs use Cor. `6.4.3`, not `ST-6-F1`). |

---

## 3. End-to-End Spine Stitching & Handoff Verification

Every cross-chunk handoff along the `Va3` + `GST` proof spine has now been checked:

| Handoff Boundary | Result | Details |
|---|---|---|
| **VA3-4 (`§4.3`) $\to$ VA3-5 (`5.7.1`, `5.1`)** | **PASS ($p \ge 5$)** | Perfection of $\mathcal{K}, \mathcal{T}$ on $\mathrm{Lie}(G_{\mathbb{Z}_{(p)}}^{\mathrm{der}}) \iff$ integrality of degree-4 tensors $\pi(\mathfrak{g}_0), B, B^*$ ($4 \le 2(p-2)$ for $p \ge 5$); minuscule weights give $s(\mathfrak{g}_0, W) = 2 < 5 \le p$; perfection of $\mathcal{K}$ automatically forces $p \nmid |Z(G_0^{\mathrm{sc}})|$; `5.1.2` cleanly separates integral reductivity (degree $\le 2(p-2)$) from rational stabilizer cutting. *(Internal gaps in `4.3.10` Claim 3 — swapped $x_\alpha/y_\alpha$, bad "Similarly", missing Lagrange step — and non-normal $R$ Henselization are cleanly repairable.)* |
| **VA3-4 (`§4.3`) $\to$ VA3-7 (`6.4.2`, `6.6.5`)** | **PASS ($p \ge 5$)** | `6.6.5.1` uses `4.3.16 1)` with a minor wording fix (*"by **some** invertible elements"* of $L \otimes O^{\mathrm{sh}}$); `4.3.11`'s $p=2$ error does not touch `6.6.5.2` ($p \ge 5$). |
| **VA3-2 (`§3.2`) + VA3-3 (`§3.3–3.4`) $\to$ VA3-6 (`§6.2`) $\to$ VA3-7 (`6.4.1*`)** | **PASS (with repairs)** | `3.3.2` transitivity, `3.4.4` normalization+smoothness, and `3.4.5.1` ($l \neq p$) are solid. `6.2.3` needs the $O_{(v_2)}^{\mathrm{sh}}$-descent repair + quasi-projectivity (`S2`); `6.2.2 b)` Step F needs $p \ge 5$ + simply connected PEL reduction; `6.4.1*` uses `6.2.2 a)` (not `b)`) for non-abelian factors and `6.2.2` B–D (not S1). |
| **ST-5 (`§6.1`) $\to$ ST-6 (`§6.2–6.4`), ST-7 (`§6.5`), ST-8 (`§8.1`)** | **PASS** | `6.1.1–6.1.2` hold for all $p \ge 2$; `6.1.5–6.1.6` ($H^1(B(k),\tilde G^0_{B(k)})=1$) are only called with $k = \overline{k}$; `6.1.7–6.1.8` match `8.1.4(ii.b)` verbatim. *(Citation/proof gaps at $p=2$ in `6.1`/`6.1.9` and omitted Tate citation in `6.1.8` are fillable.)* |
| **ST-6 (`1.6.1`, `1.6.2`) + ST-7 (`6.5.2`, `6.5.3` / `1.6.3(a)`) $\to$ ST-8 (`8.2.2–8.2.4`)** | **PASS (non-circular)** | `1.6.1` density + `1.6.3(a)` CM of Sh-canonical lifts + $E(T_3,\{h_3\}) \subseteq B(\mathbb{F})$ (via $\mathrm{Tr}(e \mid F^{1,0}) \in B(k_1)$) all stitch cleanly into `8.2.2–8.2.4`, with **no circularity** via `1.5.5(a)`. `8.2.4` closes both compact and non-compact $D_n^{\mathbb{H}}$ cases for $p \ge 5$. |
| **ST-3 (`§3.1–3.5`) $\to$ ST-4 (`1.4.1–1.4.5`) $\to$ ST-6 (`1.6.1`) & ST-7 (`1.6.3(d)`)** | **PASS (all $p \ge 2$)** | All abstract theorems **`1.4.1–1.4.5`** hold in full generality (including $p=2$, arbitrary perfect $k$, non-quasi-split $G$, and all minuscule types $A_\ell, B_\ell, C_\ell, D_\ell, E_6, E_7$). Local proof slips in `3.5.2`, `3.5.4`, `3.6.2`, `3.7.1(b)`, `3.7.2`, `4.1.2`, `4.2` are all cleanly repairable. |
| **ST-5/6 $\to$ ST-9 (`§9.1–9.8`, Thm `9.4`)** | **PASS** | All main theorems of Chapter 9 (`9.1.2`, `9.2.1`, `9.4`, `9.5.1`, `9.6.1`, `9.6.5`, `9.7.1`, `9.8.2.3–9.8.4.1`) are **true**. `ST-5-F1` (broken $\mathcal{F}_2$) does not affect any theorem in §9 (all use $\mathcal{F}_1$); `ST-6-F1` appears only in the intro and a parenthetical remark in `9.7.1` (all proofs use valid Cor. `6.4.3`). `9.6.1` needs the explicit hypothesis $v_i(\mathfrak{I}) \subseteq Ie_V$ for convergence. |

---

## 4. Major Substantive Proof Gaps (Repairable vs. Unproved)

1. **Va3 3.2.17 Step B2 (`VA3-2-F3`, known 2004 repair):** Needs a **smooth** projective toroidal compactification (so $\bar{\mathcal{A}}\setminus\mathcal{A}$ is Cartier) + **Serre–Tate** constancy on $C_0$. Step B1 ($p$-healthy part) is completely valid; Steps A, C, D need minor completions (lifted polarization + Krull intersection in Step D).
2. **Va3 6.2.2 b) Step F & 6.2.4.1* (`VA3-6-F3`):** Assumes $p > 2$ while citing $p \ge 5$ results (`6.4.2`, `6.6.5.2`), and applies `6.2.3` to a simply connected PEL group without assuming $G_2^{\mathrm{der}}$ is simply connected (repairable via simply connected cover + quotient).
3. **Va3 6.2.3 (`VA3-6-F2`, known S2):** Omits quasi-projectivity for effective Galois descent via `[Mu1, p. 112]` (satisfied in all §6 applications).
4. **Va3 5.2–5.3 (`VA3-5-F3/F4/F5`):** `5.2.17.2` confuses $G^1_K$-torsor with $G_K$-torsor ($G^1$ is connected); `5.3.3` applies Grothendieck's Existence Theorem to non-Noetherian $\widetilde{R}e$ (fix: affine open in $\mathcal{M}_N$); `5.3.4` omits Henselianity of $\widetilde{R}e$ to ensure $\widetilde{R}e^n$ is local so $m_0$ lifts the same $y$.
5. **GST 6.2.4 for $p=2$ (`ST-6-F2`):** Cites `[Fa2, Thm. 10]` for $p=2$ where it doesn't apply; cleanly bypassed by using crystal property `6.2.3(iv)` directly on $C/I_{q+1} \to C/I_q$.
6. **GST 8.2.1 (`ST-8-F3`):** Eq. `(33)` ($T_i(\mathbb{Q}_p)/T_{i,p}T_i(\mathbb{Q})$) does not control inertia at $p$ (drops $K_i^p$); statement is true via $T_i(\mathbb{Q}_p)^{\mathrm{cpt}}$ + Chevalley's congruence-subgroup theorem for tori.
7. **Va3 3.4.5.1 ($|C|=p$ case only, `VA3-3-F2/F3`):** **Fatal proof gap** in Step b) (begs the question on $H^1(C,R_1)[\pi_1]$) and false $V'\subset R$ claim. **Not used** anywhere in `Va3_2003.tex` (only the valid $l \neq p$ case is used).
8. **Va3 3.1.3.1 (non-affine case, `VA3-1-F5`):** Six major gaps in Steps 0, 1, 2, 4, 5, 6 (normalization pinching, non-quasi-projective Galois descent, Nagata preserving $L$-rationality, Artin approximation of normality). Does **not** affect `3.1.3` or `3.1.3.2` (affine, Step -1).
9. **Va3 3.2.2.1–3.2.2.3 & 3.2.3.3 2)–3) (`VA3-2-F5`):** Omits local finiteness ($O[[t]] \otimes_O \widehat{O}$ non-Noetherian) and misapplies `3.2.17` without $e < p-1$ or completion (fails for $\dim Y=1, e\ge p$). Does **not** affect `3.2.4`, `3.2.9`, or `3.2.16`.
10. **Va3 4.3.10 b) (`VA3-4-F2`, `VA3-4-F3`):** Claim 3 swaps $x_\alpha \leftrightarrow y_\alpha$, has an invalid "Similarly" for $v(-1)$, and omits the Lagrange-interpolation direct-summand proof for $\widetilde{M}(p-i)$; the non-normal $R$ step at line 3146 wrongly treats Zariski localization as finite and claims a closed embedding $U(M) \hookrightarrow G_0(M)$ implies smoothness of $G_0(M)$ (repairable via Henselization + Zariski's Main Theorem + injectivity of $\widehat{A} \hookrightarrow \widehat{B}$).
11. **GST §6.1 (`ST-5-F6`, `ST-5-F8`, `ST-5-F9`):** At $p=2$, `6.1` cites `[Fa2, §6, §8]` for $2$-adically completed $A_{\mathrm{cris}}$ (fillable via Fontaine + Cartier duality); `6.1.8` omits citing Tate's full faithfulness theorem `[Ta1, Thm. 4]`; `6.1.9(a)–(b)` under-justify the $p=2$ lift ($2$-torsion bound in formal groups over $W(k)$, and $T^{\mathrm{big}}_{\mathbb{Z}_p}$ + level-$s$/Tate steps).
12. **Streamlined companion note (Vasiu_integral_models_streamlined.tex):** Still repeats the false `3.2.3.1 6)` iff (`lines 380–393`), and in `§7` (`lines 845–852`) mistakenly claims `6.2.2.1` handles $A_{pm-1}$ by ruling out $p$-torsion in $\mathrm{PGL}_{pm}(W(\mathbb{F}))$ (false: $p$-cycle permutation matrices always have order $p$; `Va3_2003.tex` correctly uses Step F PEL + Grothendieck–Messing instead).
13. **GST §9 (`ST-9-F3`, `ST-9-F4`, `ST-9-F5`):** `9.6.1` omits $v_i(\mathfrak{I}) \subseteq Ie_V$ (needed so $u_{i,Re_V}$ and $h_{i,Re_V}^{\mathrm{corr}}$ converge); `9.1.2` and `9.4` cite `[Fa2, Thm. 10]` for $p=2$ (repairable via de Jong `[dJ, Thm. 4.1.1]` + nilpotent PD on $p\mathfrak{I}_0/p\mathfrak{I}_0^v$); `9.1.6` cites `[BM, Thm. 4.1.1]` for non-Noetherian $RP/pRP$ (true by Gabber/Lau).

---

## 5. Final 16 / 16 Coverage Summary

All **16 / 16 chunks** of `Va3_2003.tex` (7 chunks) and `GST_src/ST.tex` (9 chunks) have now been audited end-to-end. The bottom line stands unchanged: **no fatal mathematical flaw or circularity invalidates Vasiu's main theorems** (`Va3 3.2.4`, `5.1`, `5.7.1`, `6.2.2`, `6.2.3`, `6.4.1*`, `GST 1.4.1–1.4.5`, `1.6.1–1.6.3`, `6.2.4`, `8.2.3`, `8.2.4`, `9.4`), though formalizing or publishing a fully rigorous proof requires incorporating the targeted repairs catalogued in Sections 2–4 above.
