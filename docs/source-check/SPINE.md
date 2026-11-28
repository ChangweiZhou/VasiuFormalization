# Source check, stage 1: dependency spine

- **Sources.** `Va3_src/Va3_2003.tex` (arXiv math/0307098v1, the corrected version, [Va3]); `GST_src/ST.tex` (arXiv math/0208216v4, GST/[ST]); `Vasiu_integral_models_streamlined.tex`; survey arXiv:0811.2970 (data only).
- **Repo commit.** `e0ef1774e7dc2e6395665ce866fd7c78efc0936a`. **Date.** 2026-11-28.
- **Method.** I read the proofs of the main theorems in the source and followed their explicit citations ("cf. 3.2.7 10)", "[Va3, Lem. 6.2.3]", …). The Lean status in brackets is the one in `INDEX.md`. Arrows `A ⇐ B` mean that A's proof cites B.
- **Caveats.** The spine lists only dependencies that the *proofs* cite explicitly. Implicit uses, such as the standard theory of Shimura varieties from §2, are listed once. Status tags: **P** PROVED, **P?** PROVED with qualification, **D** DEFINED, **H** HYPOTHESIS, **K** KNOWN-ISSUE, **A** ABSENT.

## 1. Main theorems

### Va3

| result | statement | status |
|---|---|---|
| 5.1 (with 5.7.1, 5.8.6) | Basic result: Hodge type, p > 2, G unramified, a good (well-positioned) family of tensors of degree ≤ 2(p−2) ⇒ the normalization 𝒩 of the closure of Sh_H(G,X) in the Siegel moduli scheme is an ICM, with the EEP. | H (`Main.hodge_main`, Prop level) |
| 3.2.4 | Uniqueness of ICMs for p > 2. | P? (legacy predicate only) |
| 6.1.2* | Going up along finite maps (normalization). | H; source proof complete only in part (6.8); finished by GST 8.2.4 |
| 6.2.2 | Going down along covers (quotients). | H (`Descent.downward_descent`, Prop level) |
| 6.2.3 | Transfer of existence and EP between data with the same G^der and the same adjoint data. | K/H |
| 6.4.2 | Z_(p)-version of Deligne: an adjoint datum of abelian type has a Hodge-type cover with a good embedding. | A |
| **6.4.1*** | **Preabelian type, p ≥ 5, G unramified ⇒ the ICM exists; it has the EP and is a pro-étale cover of a quasi-projective smooth scheme.** | H (Target M) |
| 6.4.4, 6.4.11 | Models over O_(S) and the compact case (good reduction). | A |

### ST (GST)

| result | statement | status |
|---|---|---|
| 1.4.1–1.4.5 | Abstract theory: characterizations of U-/Sh-ordinariness of Shimura p-divisible objects, open dense ordinary loci in G_k. | A |
| 1.6.1 | Open dense Sh-ordinary locus 𝒪 ⊂ 𝒩_{k(v)} in a standard Hodge situation. | H (fields of `GSTCanonicalLiftDensityData`) |
| 1.6.2, 1.6.3 | Sh-canonical lifts; (a) they have CM. | H (only (a)) |
| 8.1.5, 8.1.8 | Cases of Milne's crystalline/étale tensor conjecture. | A |
| **8.2.3** | **p ≥ 3, |Z(G^sc)| a power of 2 ⇒ the normalization 𝒩₁ is an ICM of (G₁,X₁,H₁,p,v).** | H (Prop skeleton) + P? finite-level kernel |
| **8.2.4** | **The claim of Va3 6.1.2* for simple factors of type A_{2^n−1}, B_n, C_n, D_n^ℝ, D_n^ℍ; completes Va3 for D_n^ℍ, n ≥ 4, p ≥ 5.** | K/H |
| 9.4 | Canonical formal Lie group structures at Sh-ordinary points. | A |

## 2. Dependency chains

### 2.1 Va3 6.4.1* (preabelian existence), from its proof (lines 4835–4846)

```
6.4.1* ⇐ 6.4.2 [A]  (good Hodge-type cover (G1,X1) with the same adjoint)
       ⇐ 3.2.7 3) [A] (SQSPT construction), 3.2.7 2) [A] (independence of H)
       ⇐ 5.8.1 [D? GL2], 5.8.2 [A] ⇒ 5.1 [H]  (ICM with EEP for (G1,X1,H1))
       ⇐ [Mu p.139], 5.6.2 [A] (quasi-projective)
       ⇐ 6.1.2* [H]  (ICM for (G4,X4,H4))
       ⇐ 6.2.3 [K]   (to (G2,X2,H2))
       ⇐ 6.2.2 b) [H] (down to (G,X,H)) ⇐ [Mu p.112] (free quotients)
       ⇐ 3.2.2 4) [H] (EP of the quotient)
```

- **6.4.2** ⇐ 6.5.1, 6.5.1.1, 6.6.2, 6.6.5 (Z_(p) [De2 2.3.10]), 5.7.1, 4.3.14, 4.3.16; external: Deligne [De2 2.3.x] classification, Tits.
- **5.1** ⇐ 5.1.1–5.1.8 (moduli setting; 3.2.9, 3.4.2, 4.1) ⇐ 5.2 (crystalline: 5.2.5 ⇐ [Fa3 Th. 7]; 5.2.10 ⇐ 5.2.15; 5.2.12 ⇐ 5.2.17; 5.2.16 Principle B ⇐ [Bl]) ⇐ 5.3 (unramified lift: 5.3.2, 5.3.3.1, 5.3.4 → 5.3.12) ⇐ 5.4 (local deformation 5.4.1–5.4.8 ⇐ [Fa3 Th. 10], Messing) ⇐ 5.5 (⇐ 3.4.4, 3.4.1). Tensor input: 4.3.4/4.3.5 well-positioned families ⇐ 4.3.6 Prop., 4.3.10, 3.1.6, 3.1.2.1. EP input: 3.2.9 (Siegel ICM) and 3.2.2 1) (Faltings, proved in 3.2.17).
- **6.2.2** ⇐ A)–G): [Mi4 4.11, 4.13], [Mu1 p.112], the Fact (components are quotients by a Q²-torsion group) ⇐ [De1 2.4–2.5] + Sublemma (tori); B) ⇐ 3.2.2 4) and the classical purity theorem; D) ⇐ [Se 1.3] and Néron–Ogg–Shafarevich; E) ⇐ 3.4.5.1; F) ⇐ 6.2.3, 6.4.2, 6.6.5.2; 6.2.2.1 ⇐ 5.4.6, 5.6.4 (adjoint Lie σ-crystals), 3.4.5.1, 2.11.1.
- **6.2.3** ⇐ 3.2.7 3) (reduce to finite maps), 3.2.8 (toric part, injectivity), 3.2.14, 3.2.15 (open-closed embedding), [Mi3 4.7] (E_(p) étale over Z_(p)), 3.3.2 (transitivity on components), Galois descent from E_(p) using the EP of 𝒞″_p, 3.2.2 4) for EP along the pro-étale 𝒞_p/ℋ₀ cover. **The Lean package uses 3.2.3.1 6) descent (K).**
- **6.1.2*** ⇐ 6.8.0 (reductions via 3.2.7 10), 11), 6.2.3; the 16-torsion Fact ⇐ 6.2.3.1) ⇐ 6.8.1 (no ramified quadratic cover with a section; [P? local core]) ⇐ 6.8.2: a) smooth compactifications (⇐ 3.2.11, 3.3.2), or b) density of reductions of special points (⇐ [Va2] = GST, i.e. ST 8.2.2) ⇒ 6.8.3, 6.8.5; the remaining non-compact D_l^ℍ cases (6.8.6) are completed by **ST 8.2.4**.

### 2.2 ST 8.2.3–8.2.4 (lines 2865–2898)

```
8.2.4 ⇐ 8.2.3, Va3 3.2.7 10) [A], proof of Va3 6.2.3 [K] (or [Va6 Prop 2.4.3])
8.2.3 ⇐ 1.5.3 [H?]  (𝒩 regular, formally smooth)
      ⇐ Va3 6.2.3.1 [A] (2^m-torsion pro-finite Galois covers of components)
      ⇐ [Mi1 Lem 4.13] (surjectivity), Va3 3.3.2 [P? GL2] (transitivity)
      ⇐ 8.2.2 [H] (W(F)-points; components geometrically connected)
      ⇐ proof of Va3 6.8.1 [P? local core] (no degree-2 cover with a section)
      ⇐ SGA2 X 3.4(i) Zariski–Nagata purity [H; proved only for free B and local dim 2]
      ⇐ proof of Va3 3.4.1 [P? partial] (finite-type quotient 𝒩/H^(p))
      ⇐ Va3 3.2.3 2) [D] (smooth integral model), Va3 3.2.3.1 5) [P, smooth class only] (EP)
8.2.2 ⇐ 1.6.1 [H] (density of Sh-canonical lifts), 1.6.3(a) [H] (CM), 1.5.1,
        Va3 3.1.3 [A] (T1 extends over Z_(p)), 8.2.1 [H]
8.2.1 ⇐ [Mi2 Lem 4.10], reciprocity [Mi1 §1], class field theory [Lan XI §4 Thm 4]
8.2 preamble ⇐ [Ti2 1.10.2, 3.8.1], Fact 2.3.12, Lemma 2.3.9, [DG XXII 4.3.2], [Mi1 Lem 4.12], [De2 Cor 5.4]
```

### 2.3 ST 1.6.1 and 1.6.3 (inputs of 8.2.2)

- 1.6.1 ⇐ §6.3 (6.3.1–6.3.5) ⇐ §6.2 (6.2.1–6.2.9; 6.2.4 is the GD-ring deformation theorem ⇐ [Fa2]) ⇐ §6.1 (6.1.1 Fontaine comparison ⇐ [Fa], 6.1.2–6.1.9) ⇐ the abstract theory 1.4.1–1.4.5 (§3: 3.1.x, 3.3–3.8; §4: 4.1–4.3) ⇐ §2 (slope filtration 2.2, reductive group schemes 2.3, Z_p-structures 2.4, Lie F-isocrystals 2.5, the ten group schemes 2.6, opposition 2.7, crystalline complements 2.8).
- 1.6.3(a) ⇐ 6.5.3 ⇐ 6.5.2 (Hodge cycles), 6.1.x, 4.1.4–4.1.7 (canonical cocharacters, automorphisms).

## 3. The M1 path (modular curve / GL2)

The Lean M1 endpoint is `modular_targetMSpine_sourceFaithful` (`RequestProject/Vasiu/ModularFullPrimeToPICM.lean`) feeding `TargetMSourceFaithfulInput` (`RequestProject/Vasiu/TargetMSourceFaithful.lean`). Source statements on that path:

| layer | source items | status |
|---|---|---|
| Shimura datum, canonical model, generic identification | Va3 2.3, 2.4, 2.6, 2.7, 2.8, 2.9, 2.11; 3.3.1 | H / P? (GL2 pieces: CM reflex norm, level-3 complex uniformization) |
| Test class | Va3 3.2.1 1)–2) | D (`IsExtensibleOpen`, `IsHealthyRegular`) |
| Faltings purity | Va3 3.2.2 1), 3.2.17 (Step B corrected 2004) | H / K |
| Integral model, smoothness, EP, ICM | Va3 3.2.3 1), 2), 3), 6) | D (`FullPrimeToPICM`, `IsFullPrimeToPCanonicalModel`) |
| EP permanence | Va3 3.2.3.1 5) [P], 5′) [P?], 6) [K]; 3.2.2 4) [H]; 3.2.3.2 a) [H]; 3.2.3.3 [P?] | mixed |
| Uniqueness | Va3 3.2.4 | P? (legacy predicate) |
| GL2 ICM (the classical route) | **Va3 3.2.9** (Siegel, g = 1): Mumford's moduli scheme, plus EP from [Mi4 pp.170–171] ⇐ 3.2.2 1) | A in Lean. The open input `ModularLevelwiseExtension` is exactly this EP content |
| Components, normalization | Va3 3.3.2 [P? GL2 toric], 3.4.1 [P? partial], 3.4.4 [P? legacy] | — |
| Transfer to other data with the same adjoint group | Va3 6.2.3 [K], 6.2.3.1 [A], 3.2.7 3) and 10) [A], 3.2.14 and 3.2.15 [H] | — |
| GST transfer | ST 8.2 preamble, 8.2.1 [H], 8.2.2 [H] ⇐ 1.6.1 [H], 1.6.3(a) [H], Va3 3.1.3 [A]; 8.2.3 [H + P? kernel] ⇐ Va3 6.8.1 [P? local], SGA2 purity [H, partial]; 8.2.4 [K] | — |
| Good embedding (rank two) | Va3 4.3.4–4.3.6, 5.8.1, 5.8.6 | D?/P? (GL2 only) |

**Observation.** For G = GL2 the M1 statement itself (the existence of the ICM of the modular curve) needs only the classical route: 3.2.9 + 3.2.3 + 3.2.2 1)/3.2.17. Lemma 6.2.3 and GST 8.2.3–8.2.4 enter only when transferring to a datum with the same adjoint but a different centre, such as the repo's toric target (GL2 × G_m, X × {pt}) or the corrected Hodge-cover route. Stage 2 should confirm which of these two routes the M1 milestone actually intends. The open Lean inputs are `ModularLevelwiseExtension` (the Va3 3.2.9/[Mi4] content) and the generic identification (Va3 2.8).

## 4. The Target-M / preabelian / D_n^ℍ path

Va3 6.4.1* ⇐ {6.4.2, 6.5–6.6} (good covers) + {5.1 with §4.3 tensors and §5 crystalline/deformation theory} (Hodge-type ICM) + 6.1.2* (going up; via 6.8.0–6.8.6, plus ST 8.2.4 for the D_n^ℍ residue) + 6.2.3 (transfer) + 6.2.2 b) (going down) + 3.2.2 4) (EP of quotients).

D_n^ℍ residue (n ≥ 4, p ≥ 5): Va3 6.8.6 → ST 8.2.4 ⇐ 8.2.3 ⇐ 8.2.2 ⇐ ST 1.6.1/1.6.3(a), whose proofs occupy ST §§2–6. ST 8.2.3 needs |Z(G^sc)| to be a power of 2, which holds for D_n^ℍ.

Lean: `TargetMSourceFaithfulInput` / `targetMSpine_sourceFaithful` assemble the conclusion from a supplied `FullPrimeToPICM`; `GST824IntermediateDatum` / `gst_section_8_2_4_residual_DnH` and `gst_8_2_4_preabelian_transfer_sourceFaithful` assemble the D_n^ℍ step from a supplied transfer theorem. Every geometric input is a hypothesis. The Va3 6.2.3 package carries the known-false field T.

## 5. External results relied on along the spine

| external result | where used | Lean |
|---|---|---|
| Faltings purity [Fa4] / Vasiu, Michigan Math. J. 52 (2004) | Va3 3.2.2 1), 3.2.17, 3.2.4, every EP argument | H (`FaltingsHealthyTheorem`) |
| Zariski–Nagata purity [SGA2 X 3.4(i)] | Va3 3.2.3.2 a), 6.2.2 B); ST 8.2.3 | H; proved for free B and for local dim 2 (`Conditional/ZariskiNagataPurityDischarge.lean`, `Foundations/PurityDimensionTwo.lean`) |
| Néron–Ogg–Shafarevich, [Se 1.3] | Va3 3.2.1.1 4), 6.2.2 D) | A |
| Mumford GIT quotients [Mu1 p.112], Siegel moduli [Mu] | Va3 3.2.9, 6.2.2 A), 6.4.1 | A (affine finite quotients only: `Concrete/AffineFiniteGroupQuotient.lean`) |
| Deligne [De1, De2] (canonical models, 2.1.1, 2.3.x, Cor. 5.4) | Va3 §2, 3.3.2, 6.2.2, 6.4.2; ST 8.2 | A/H |
| Milne [Mi1–Mi4] (4.11–4.13, 4.7, Lem. 4.10/4.12/4.13) | Va3 3.2.9, 6.2.2, 6.2.3; ST 8.2 | A |
| Faltings integral comparison [Fa3 Cor. 9, Th. 7, Th. 10]; Fontaine | Va3 5.2–5.4; ST 6.1–6.2 | A (Witt/PD/Messing infrastructure only) |
| Grothendieck–Messing deformation theory | Va3 3.2.17 Step D, 5.3–5.4; ST 6.2 | A (infrastructure) |
| Faltings–Chai [FC] (toroidal compactification, extension) | Va3 3.2.17 Step B, 3.2.2.1 | A |
| BLR (Néron models, smoothening, approximation) | Va3 3.1.3.1, 3.2.2.1, 3.2.3.2 b) | A (Néron smoothening work exists under `docs/NERON_*`; not linked to these items) |
| SGA3 / Bruhat–Tits / Tits | Va3 3.1, 4.3; ST 2.3, 8.2 | partial (`Concrete/ReductiveGroupSchemeSGA3.lean`: `IsSplitReductiveSGA3`) |
| Class field theory [Lan], reciprocity [Mi1 §1] | ST 8.2.1 | H (`GSTTorusLiftData`) |
| Kisin, de Jong (alternatives; survey Methods II–III) | not on the Va3/ST spine | A |
