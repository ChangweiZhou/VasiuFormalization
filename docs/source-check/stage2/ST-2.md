# Stage 2 check, chunk ST-2

- **Chunk.** ST-2 (priority P2).
- **File and lines.** `GST_src/ST.tex`, lines 792–1179: §1.7–1.10 (applications, literature, motivation, organization) and Chapter 2 (preliminaries, §§2.0–2.8).
- **Date.** 2026-11-28.
- **Repo commit.** `3b9c7a62ef2312e6806599a49c3e8c3888a1df25`.
- **Also read.** ST §1.2.1 and §1.3.2–1.3.8 (definitions used throughout Chapter 2); Va3 3.1.2.1 (cited in 2.3.10); the uses of 2.3.9 and 2.3.12 in ST §6.1 (line 2220) and §8.2 (line 2875).
- **How references were checked.** References to SGA3, Borel, Tits, Jantzen, Bourbaki, Kottwitz, Katz and Fontaine were checked from memory only. They are marked "external, from memory" where it matters.

## Summary

- §§1.7–1.10 are expository: announcements and pointers to Chapters 5–9. They contain no proofs to check. One self-reported erratum is worth recording: [Va1, Thm. 5.1] is correct only when 𝔦₀ ≤ 2 (line 846).
- I found **no ERROR** in Chapter 2. Every proof I traced step by step holds, sometimes after a small repair:
  - Lemma 2.2 and Corollary 2.2.1;
  - 2.3.2–2.3.7;
  - 2.3.8 (a)–(f) and (h);
  - **2.3.9**, 2.3.10, 2.3.11 and **2.3.12**;
  - 2.4.1–2.4.8;
  - 2.5.1, 2.5.3 and 2.5.4;
  - 2.6.1–2.6.3 and 2.6.5;
  - 2.7.1–2.7.3;
  - 2.8.1–2.8.3 and 2.8.5–2.8.7.
- The two results that ST §8.2 relies on hold in the generality in which §8.2 uses them:
  - Lemma 2.3.9: a homomorphism of reductive group schemes over a DVR that is an isomorphism on the generic fibre is an isomorphism.
  - Fact 2.3.12: the Zariski closure of a subtorus of the generic fibre of a torus over W(k) is a subtorus.
- **Findings:** 1 GAP (fillable, local), 1 CITATION (low confidence), 6 MINOR (definitional or notational slips that do not change the truth of any statement).
- **Most relevant to a formalization.** The definition of "quasi-opposite pairs" in 2.3.8 (g)(ii) as printed omits the conjugation by g (F1). Lean should encode the corrected version, which is the one 2.7.1 actually uses.

## Findings

### ST-2-F1: definition of quasi-opposite pairs omits the conjugation

- **Location and class.** `ST.tex:983` (2.3.8 (g), third paragraph). MINOR (definitional slip).
- **Confidence / impact.** High; local only (used in 2.3.8 (h), 2.7.1, 2.7.2 and Chapter 3).
- **Claim.** Condition (ii) requires that "𝔰₁ and 𝔰₂ are opposite with respect to a (any) maximal torus of gQ₁g⁻¹ ∩ Q₂".
- **Argument.**
  - 𝔰₁ is a Q₁-submodule. In general it is not normalized by a maximal torus of gQ₁g⁻¹, so the condition as printed is not meaningful unless g ∈ Q₁.
  - The intended condition is that g(𝔰₁) and 𝔰₂ are opposite. This is how it is used:
    - 2.7.1 proves that hg(W^γ(𝔤,φ)) is opposite to W_{−γ}(𝔤,φ), with conjugating element hg;
    - 2.3.8 (h) first conjugates to the case g = 1.
  - With the correction, both "(any)" claims are true:
    - Any two g with gQ₁g⁻¹ opposite to Q₂ differ by u ∈ R_u(Q₂)(∗) on the left and q ∈ Q₁(∗) on the right (opposites of Q₂ are R_u(Q₂)-conjugate, SGA3 XXVI 4.3.2, external, from memory). Both 𝔰ᵢ are stable under these elements.
    - Maximal tori of the common Levi are conjugate étale-locally by elements that preserve both modules.
- **Second slip in the same paragraph.** \overline{∗} is defined only for ∗ = W(k). For ∗ = B(k), reading it as B(\bar k) would be wrong, because a maximal torus of H_{B(k)} need not split over B(\bar k). It must mean an algebraic closure. This is harmless in the text: 2.7 applies the definition only to tori that come from W(k) and split over W(\bar k).
- **Suggested fix.** In (ii), replace "𝔰₁ and 𝔰₂" with "g(𝔰₁) and 𝔰₂". Set \overline{k} = \bar k and \overline{B(k)} = an algebraic closure.
- **Lean relevance.** Any Lean definition of quasi-opposition should use g • 𝔰₁. The printed version is either vacuous or false in the cases where it is applied.

### ST-2-F2: "disjoint union" in Lemma 2.5.1

- **Location and class.** `ST.tex:1043` (proof of Lemma 2.5.1). MINOR.
- **Confidence / impact.** High; local only.
- **Claim.** "Φ = −Φ^{≥0} ∪ Φ^{≥0} is a disjoint union."
- **Argument.** The roots α with 𝔍(α) = 0 (the roots of 𝔠₀ = Lie(C₀)) lie in both sets. So the union is disjoint only when C₀ is a torus. The parabolic-subset criterion (Bourbaki VI §1.7, external, from memory) needs only Φ = P ∪ −P together with closedness, so the conclusion stands. In fact Φ^{≥0} = {α : ⟨α,ν⟩ ≥ 0} is the standard parabolic attached to ν.
- **Suggested fix.** Drop "disjoint".
- **Lean relevance.** None.

### ST-2-F3: μ(p) should be μ(1/p) in the formula for Ψ

- **Location and class.** `ST.tex:1023` (2.4.3, second paragraph). MINOR.
- **Confidence / impact.** High; local only.
- **Claim.** "Ψ(x_i) = φ(p^{n_i}x_i) = σ_φ(μ(p)(p^{n_i}x_i))."
- **Argument.** σ_φ := φμ(p), so φ = σ_φ μ(1/p), as 2.4.5 and 2.6.1 themselves state. The correct formula is therefore σ_φ(μ(1/p)(p^{n_i}x_i)). The conclusion is unaffected:
  - μ(1/p) acts on F̃^j by p^j with j ∈ {−1,0,1}, so μ(1/p)(p x) is integral;
  - the same holds for μ(p).
  - In either case Ψ(Lie(G^ad)) ⊆ Lie(G^ad).
- **Suggested fix.** Replace μ(p) with μ(1/p).
- **Lean relevance.** Only relevant if the formula is transcribed literally.

### ST-2-F4: wrong ambient group for the Zariski closure of L̃⁰

- **Location and class.** `ST.tex:1100` (2.6.5, last paragraph). MINOR.
- **Confidence / impact.** High; local only.
- **Claim.** "Let L̃⁰_G(φ) be the Zariski closure of L̃⁰_G(φ)_{B(k)} in P_G^+(φ)."
- **Argument.** L̃⁰_G(φ)_{B(k)} is a Levi subgroup of P̃_G^+(φ)_{B(k)} ⊇ P_G^+(φ)_{B(k)}. When the inclusion is strict, it is not contained in P_G^+(φ)_{B(k)}. For example, if P̃^+ = G then L̃⁰ = G. So the closure must be taken in P̃_G^+(φ), or equivalently in G. 2.7.3 then also gives the closure in P̃_G^−(φ), which is consistent with this reading.
- **Suggested fix.** Replace "in P_G^+(φ)" with "in P̃_G^+(φ)".
- **Lean relevance.** None.

### ST-2-F5: slope notation W(δ_i)(Lie(G_i)[1/p], φ) is not literally defined

- **Location and class.** `ST.tex:1098` (2.6.5); also 2.6.6, 2.7.2 and 2.7.3. MINOR (notation).
- **Confidence / impact.** High; local only.
- **Claim.** The text writes W(δ_i)(Lie(G_i)[1/p], φ).
- **Argument.**
  - When Γ(i) ≠ i, φ does not normalize Lie(G_i)[1/p], so (Lie(G_i)[1/p], φ) is not an F-isocrystal.
  - The meaning must be W(δ_i)(Lie(G^ad)[1/p], φ) ∩ Lie(G_i)[1/p].
  - This reading is consistent. The slope decomposition of (N, φ) equals that of (N, φ^r) with slopes multiplied by r, and φ^r preserves each Lie(G_i) when r is a multiple of the Γ-orbit lengths. So W(γ) is the direct sum of its intersections with the factors.
  - With this reading, δ_i = δ_{Γ(i)} and the other claims of 2.6.5 follow as stated. The same identity is in fact written in 2.6.5 itself: "⊕W(δ_i)(…) = ⊕W^{δ_i}(𝔤[1/p],φ) ∩ Lie(G_i)[1/p]".
- **Suggested fix.** Define the notation explicitly.
- **Lean relevance.** A formal definition must use the intersection form.

### ST-2-F6: Lemma 2.8.3 proof needs 𝔽_{p^d} ⊆ k (and has a typo)

- **Location and class.** `ST.tex:1146–1150` (proof of Lemma 2.8.3). MINOR.
- **Confidence / impact.** High; local only.
- **Claim.** "M̃₀ := ⊕_j W(𝔽_{p^{d}}) e_j is the W(𝔽_{p^d})-submodule of M̃ formed by the elements fixed by p^{−Σm_j} φ̃^{d}."
- **Argument.**
  - The submodule makes sense only if 𝔽_{p^d} ⊆ k. In general the fixed points are ⊕ W(k ∩ 𝔽_{p^d}) e_j.
  - The fix is easy: pass to \bar k first (a non-trivial decomposition into circular pieces stays non-trivial). Alternatively, run the argument on all unimodular vectors of M̃: it uses only valuations of coordinates.
  - The order definition has a typo: "f_x([u]) = f_x([u])" should read "f_x([u]) = f_y([u])".
- **Verification of the rest.** I checked the two "it is easy to see" steps.
  - Write F_x(s) = Σ_{u≤s} f_x([u]). Then F_x(s) = min_j (v(c_j) + Σ_{t<s} m_{j+t}).
  - Hence F_x ≤ F_{e_{j₀}} pointwise for every unit coordinate j₀, and similarly F_{x₀} ≤ F_{x₁} for a unimodular projection x₁. Pointwise ≤ of cumulative sums implies ≤ in the lexicographic order on f.
  - For x₁ ∈ M̃_{d₀}, the function f_{x₁} has period dividing rk(M̃_{d₀}) < d. One full turn multiplies by p^{Σm′} times a σ^r-twist, which preserves valuations.
  - So the contradiction is valid.
- **Suggested fix.** Add "we may assume k = \bar k" at the start of the proof and fix the typo.
- **Lean relevance.** None.

### ST-2-F7: existence of h in §2.7 needs a lifting step

- **Location and class.** `ST.tex:1112` (§2.7 set-up). GAP (fillable).
- **Confidence / impact.** Medium; local (feeds 2.7.1–2.7.3 and Chapter 3).
- **Claim.** There is h ∈ G(W(k)) that normalizes T and makes hgP_G^+(φ)g⁻¹h⁻¹ opposite to P_G^−(φ) with respect to T, "cf. [Bo, 21.12] for the existence of h modulo p".
- **The two steps left implicit.**
  1. The type of gP^+g⁻¹ must be the opposition-involution image of the type of P^−. This holds because P^+_{B(k)} and P^−_{B(k)} are opposite (2.6.6), and types are invariant under conjugation and specialization.
  2. An element of N_G(T)(k) must lift to N_G(T)(W(k)). This holds because N_G(T) is smooth over W(k) (SGA3 XI, external, from memory) and W(k) is henselian.
- **One more check.** T is only a maximal torus of a Borel subgroup over a perhaps non-closed k. It still equals Z_G(S) for a maximal k-split torus S, because maximal tori of B_k are B(k)-conjugate. So the relative Weyl element w₀ lifts to N(S)(k) ⊆ N(T)(k).
- **Suggested fix.** Add these two sentences to the text.
- **Lean relevance.** None at present.

### ST-2-F8: citation for conjugacy of maximal split tori in a parabolic

- **Location and class.** `ST.tex:927` (2.3.1 (d)), used in 2.3.8 (f). CITATION.
- **Confidence / impact.** Low; local only.
- **Claim.** In a parabolic subgroup P₁ over L (char 0 or perfect), maximal split tori are P₁(L)-conjugate, citing [Bo, V, Thm. 15.14].
- **Argument.** As I recall (external, from memory), Borel 15.14 concerns connected solvable groups. The statement for an arbitrary connected L-group, parabolics included, is Borel–Tits (IHES 27, Thm. 4.21) or Borel 20.9 (ii) applied to the Levi plus the solvable case for the unipotent radical. The statement itself is true.
- **Suggested fix.** Cite Borel–Tits 4.21.
- **Lean relevance.** None.

### Other slips (MINOR, no separate id)

- **2.3.10 statement.** "Im(G₂(V) → G(K))" should read G₁(K).
- **2.3.8 (e) and (f).** "g ∈ G(W(k))", "Ker(G(W(k)) → G(k))" and "parabolic subgroup scheme of G" should read H, or Q in (f): the group in this paragraph is H.
- **2.5.5.** "N is isomorphic to 𝔾^{dim(U_k)}" should read 𝔾_a^{dim(U_k)}.
- **2.8.2.** "The triple (M̃, φ̃, T̃^big) is a Shimura filtered p-divisible object" should read "Shimura p-divisible object" (the filtered object is the quadruple).
- **2.6.4.** (M,φ,GL_M) is not a Shimura p-divisible object when b − a ≥ 2, because μ is then not minuscule on End(M). The constructions of 2.6.1–2.6.3 still make sense in that case, since they use only the Lie F-isocrystal, so the example is fine.

## Per-statement table

| id | verdict |
|---|---|
| 1.7 | expository (announces 7.2.2, 8.2.4, 9.4, 9.5.1, 9.5.2, 9.6–9.8); not checked, see ST-7/8/9 |
| 1.8 | expository; records the self-reported erratum "[Va1, Thm. 5.1] correct only for 𝔦₀ ≤ 2" |
| 1.9 | expository (future work [Va8]); nothing to check |
| 1.10 | expository |
| 2 (intro: tensor conventions, F⁰-filtration, hyperspecial and torus remark, slope decomposition over k) | OK. The Galois-descent argument for the B(k)-rationality of the slope decomposition is correct. The torus extends uniquely because tori over W(k) correspond to unramified Galois lattices. |
| 2.1 | OK (notation). F^1(Lie G^ad) = F̃^1(𝔤) is legitimate: U maps isomorphically onto the unipotent radical in G^ad. |
| 2.2 | OK. I checked the valuation estimate p^{i_M}σ^m(c_{l,q})p^{m₀(n_{l,2}−n_{q,1})} ∈ W(k). The appeal to Katz 1.4.x (Newton polygon as the limit of Hodge polygons of iterates) is correct (external, from memory). |
| 2.2.1 | OK ((p φ_i)^m = Ad(h_m)(p φ_i)^m on Lie(G); slopes shift by 1) |
| 2.3, 2.3.1 (a)–(c) | OK (Borel 14.22, 20.9 (iii); external) |
| 2.3.1 (d) | true; F8 (citation) |
| 2.3.2 | OK |
| 2.3.3 | OK (Φ₁ ⊆ Φ₂ ⇔ Φ₂^u ⊆ Φ₁^u holds trivially because Φ∖P = −P^u) |
| 2.3.4 | OK |
| 2.3.5 | OK (Φ₁^u spans X(T) for adjoint, simple H; the reduced kernel is finite, normal, hence central, hence trivial) |
| 2.3.6 | OK |
| 2.3.7 | OK |
| 2.3.8 (a)–(e) | OK; G/H slips in (e) |
| 2.3.8 (f) | OK; slip; see F8 |
| 2.3.8 (g) | F1 |
| 2.3.8 (h) | OK with the corrected definition. Bruhat decomposition Q₁wQ₃ with w ∈ N(T)(k) for T split; the opposite of a T-stable summand is unique. |
| **2.3.9** | **OK.** Ker(l\|T₁) is of multiplicative type with trivial generic fibre, hence trivial. The special-fibre kernel has trivial intersection with a maximal torus, so it is finite. Zariski's Main Theorem then gives an open immersion, which is onto because the fibres are connected. Its use at line 2875 (G_{1,ℤ_p}/T_{1,ℤ_p} → G_{ℤ_p}) is within its hypotheses. |
| 2.3.10 | OK (needs k infinite for Va3 3.1.2.1 a), as stated; Tits 3.8.1 uniqueness of the reductive model; typo G→G₁) |
| 2.3.11 | OK (minuscule ⇒ a single W-orbit of weights, so all composition factors are L(ϖ) and the dimension count closes; the "classical" hypothesis is not needed) |
| **2.3.12** | **OK** (split case: X(T) = Y ⊕ Y′; a split torus over W(k) is determined by its generic fibre; base change to \bar k is harmless because closure commutes with flat base change). Its use over ℤ_p at line 2875 and over ℤ_(p) via ℤ_p at line 2220 is fine. |
| 2.3.13 | OK (SGA3 XIX 2.8, XXVI 1.13; external) |
| 2.4 (σ_φ, M_{ℤ_p}) | OK (σ_φ(M) = M follows from 1.3.2 (a); σ_φ(𝔤) = 𝔤 by saturation and rank) |
| 2.4.1 | OK |
| 2.4.2 | OK |
| 2.4.3 | OK; F3 |
| 2.4.4 | OK (μ is defined over W(k), so Galois permutes its images in the simple factors) |
| 2.4.5 | OK (φ⁻¹(𝔤) = μ(p)σ_φ⁻¹(𝔤)) |
| 2.4.6 | OK |
| 2.4.7 | OK |
| 2.4.8 | OK (μ₁ is also a Hodge cocharacter of (M,gφ,G) because (gφ)⁻¹(M) = φ⁻¹(M); g₁ ∈ G(B(k)) ∩ GL_M(W(k)) = G(W(k))) |
| 2.5 | definition |
| 2.5.1 | OK; F2 (ν is B(k)-rational by the descent argument at the start of Chapter 2) |
| 2.5.2 | OK |
| 2.5.3 | OK. P′ ⊆ P have the same generic and special fibres, with P′ flat. This gives P′ = P: J/I is p-power torsion, and J = I + pJ because A/J is p-torsion-free, so J/I = 0. |
| 2.5.4 | OK. U_α(W(k)) = exp(Lie U_α) because the divided powers X_α^{(n)} preserve every G-stable lattice. |
| 2.5.5 | OK; typo 𝔾 → 𝔾_a |
| 2.6 | heading |
| 2.6.1 | OK |
| 2.6.2 | OK (L⁰ = centralizer of ν, which contains a maximal torus, so it is connected; it is a Levi subgroup because its root set is {𝔍 = 0} inside {𝔍 ≥ 0}) |
| 2.6.3 | OK (Kottwitz §3 for the factorization of ν through G_{B(k)}, external; then 2.3.13 and 2.3.9) |
| 2.6.4 | OK (see the 2.6.4 slip above) |
| 2.6.5 | OK; F4, F5 |
| 2.6.6 | OK |
| 2.6.7 | OK |
| 2.7 (set-up) | F7 (gap, fillable) |
| 2.7.1 | OK (h̃ ∈ U^−(B(k)) conjugates T into L⁰ by conjugacy of tori in solvable groups with split unipotent radical; uniqueness of the opposite; (3b)) |
| 2.7.2 | OK (W(δ) = W^δ because δ is the maximal slope; reduce mod p factor by factor) |
| 2.7.3 | OK (Chevalley involution relative to T̃, which splits over B(\bar k); 2.3.1 (b) applied to the generic fibres) |
| 2.8 | heading |
| 2.8.1 | OK. Uniqueness among cyclic groups: the single-slope parts M∩W(γ) are canonical, and each is handled by 1.2.1 (b) for p ≥ 3 and 1.2.1 (c) for p = 2, so the p = 2 case is fine. |
| 2.8.2 | OK; slip ("triple") |
| 2.8.3 | OK; F6 |
| 2.8.4 | definition |
| 2.8.5 | OK (I^n R[1/p] ∩ R = I^n for R = W(k)[[x]]) |
| 2.8.6 | OK ((p, I)^{m(p−1)+1} ⊆ pR̃^{PD} and p^m ≥ m(p−1)+1) |
| 2.8.7 | OK. I checked that Re_V is a ring ([(n+m)/e]! / ([n/e]![m/e]!) ∈ ℤ), that h_V is well defined, that I_{e_V} is nil modulo p, and that [e](I_{e_V}) ⊆ pRe_V for e ≥ p e_V. |

**Lean.** INDEX lists every ST-2 statement as having no Lean counterpart. Nothing in this chunk is encoded as a Lean hypothesis, so no Lean hypothesis is affected. If 2.3.9 or 2.3.12 are formalized for the §8.2 path, they can be stated exactly as printed.

## Cross-chunk notes

1. **ST-8 (§8.2, line 2875).** The surjection G_{1,ℤ_p}(ℤ_p) → G_{ℤ_p}(ℤ_p) also needs H¹(ℤ_p, T_{1,ℤ_p}) = 0 (Lang's theorem over 𝔽_p plus Hensel). That step is not part of 2.3.9 or 2.3.12; ST-8 should confirm it is stated.
2. **ST-3 and ST-4 (Chapter 3).** Wherever "quasi-opposite" (2.3.8 (g)) is invoked, check that the conjugated module g(𝔰₁) is what is actually compared (F1).
3. **ST-5 and ST-6 (line 2220).** Fact 2.3.12 is applied over ℤ_(p) "via ℤ_p". Taking Zariski closure commutes with the faithfully flat base change ℤ_(p) → ℤ_p, and being a torus descends, so this use is fine.
4. **Low-confidence question, not a finding.** 2.1 and 2.4.5 view G^ad as a closed subgroup scheme of GL_{Lie(G^ad)} via Ad. For p = 2 (and possibly p = 3 for some types), I could not confirm from memory that Ad: G^ad → GL(Lie G^ad) is a closed immersion for every adjoint type. I checked that it is for PGL₂ (the centre of 𝔭𝔤𝔩₂ is trivial in characteristic 2). If some type fails, 2.4.5 would need G^ad replaced by its image. Whoever checks the p = 2 statements (ST-5, ST-9) may want to verify this.
5. **SOURCE_LEDGER.** This chunk contains the self-reported erratum "[Va1, Thm. 5.1] correct only when 𝔦₀ ≤ 2; fixed by the induction of Remark 1.4.7" (line 846).
