# Stage-2 source check: ST-7

- Chunk: ST-7 (priority P2)
- File and lines: `GST_src/ST.tex` lines 2549–2765. This covers §6.5 (proofs of Theorems 1.6.2 and 1.6.3, Condition **W**) and §7 (Newton polygon 𝔑_0, mod-p interpretation, p-ranks, Sh-ordinary locus 7.4.1, the U-ordinary example 7.5).
- Date: 2026-11-28
- Repo commit: `3b9c7a62ef2312e6806599a49c3e8c3888a1df25`
- Cross-read: ST 1.2.1, 1.3.7, 1.3.8, 1.4.3, 1.5.2, 1.6.1–1.6.3, 2.8.1, 4.1.4, 6.1.1–6.1.4, 6.2.1, 6.4.1–6.4.6.

## Summary

- §6.5 (Theorems 1.6.2, 1.6.3(a)–(d)) is sound. There is one fillable gap in 6.5.3: π ∈ C_π is never justified (F3), and there are several slips (F4, F5, F7).
- **1.6.3(a), CM of U-canonical lifts over W(F), holds.** This is the only part of the chunk on the M1 path (via ST 8.2.2). The Lean field `canonicalLift_hasCM` therefore encodes a true statement.
- **ERROR, Proposition 7.3.3:** the closed formula for the p-rank when q = 2q_0 is wrong. The exponent must be q_0, not q. For m = 1, q_0 = n = 1 the stated value is 2/3, which is not an integer (F1).
- **ERROR in the proof of Theorem 7.4.1:** the key step claims the canonical cocharacters are central in the GL-centralizer of Frobenius. This is false: a Hilbert–Blumenthal surface at an inert prime is a counterexample (F2). The reduction to "injective on F-points" also omits a step (F6). Whether 7.4.1 holds for general Hodge type is left open here; it holds in PEL cases by a moduli argument.
- §7.1, §7.2 and §7.5 are essentially correct, with small gaps (F8–F10).
- Counts: ERROR 2 (F1, F2), GAP 5 (F3, F6, F8, F9, F10), MINOR 3 (F4, F5, F7). No HYPOTHESIS or CITATION findings.

## Findings

### ST-7-F1: wrong closed formula for the p-rank when q = 2q_0
- Location: `GST_src/ST.tex:2701` (statement) and `:2719` (last display of the proof).
- Statement: 7.3.3.
- Class: ERROR. Confidence: high. Impact: local only.
- Claim: if q = 2q_0, the p-ranks of Sh-ordinary points are r/2^{q-1}·((m+1)/(2m+1))^q.
- Argument:
  - The proof correctly computes dim W(0) = C(2m,m)^{q_0}·C(2m+2,m+1)^{n-q_0}. Here |I_0| = q_0, because G_{0,F} has q_0 simple factors.
  - With C := C(2m+2,m+1) and 2r = C^n we have C(2m,m)/C = (m+1)/(2(2m+1)).
  - So dim W(0) = 2r·((m+1)/(2(2m+1)))^{q_0} = (r/2^{q_0-1})·((m+1)/(2m+1))^{q_0}.
  - The printed formula replaces q_0 by q = 2q_0.
  - Sanity check (A_3, V = ∧²C⁴, m = 1, q_0 = n = 1, 2r = 6): the true p-rank is C(2,1) = 2. The paper's formula gives (3/2)·(4/9) = 2/3.
- Suggested fix: replace q by q_0 in both places: (r/2^{q_0-1})·((m+1)/(2m+1))^{q_0}. The inequality "≥ 2^n > 1" and the "p-rank 1 iff …" conclusion are unaffected. Remark 7.3.4 (case q = q_0) is correct.
- Lean relevance: none (ABSENT).

### ST-7-F2: Theorem 7.4.1, the canonical cocharacters need not commute
- Location: `GST_src/ST.tex:2733`.
- Statement: 7.4.1.
- Class: ERROR in the proof. The theorem's status is open in general (see below).
- Confidence: high that the step fails; low on whether the theorem is true in general.
- Impact: local only. 7.4.1 is cited in §1.9 but is not on the M1 path.
- Claim: "The generic fibre of μ̃_i … factors through the center of the identity component of the centralizer of (φ̃_0)^l in GL_{M̃_0[1/p]}, cf. 6.5.3 (a)". Hence μ̃_1 and μ̃_2 commute, and by Lemma 3.1.1 they coincide.
- Argument:
  - Property 6.5.3(a) gives centrality only in C_π. That is the centralizer inside the group G̃_i built from the tensors of z_i, and it also gives centrality in the Mumford–Tate group G̃_{A_i}. It says nothing about the GL-centralizer C_π^big.
  - Since y_1 ≠ y_2 is exactly the situation under study, the two tensor families, and hence G̃_1 and G̃_2, may differ.
  - The claim about the GL-centralizer is false. Take a Hilbert–Blumenthal surface with p inert (r = 2, q = 2). By 7.1.3 / 7.3.4, 𝔑_0 has slopes 0, 1/2, 1/2, 1, so A_F ~ E_ord × E_ss.
  - For the Sh-canonical lift, F^1 ∩ M_{1/2} has rank 1. So μ̃ acts on the rank-2 slope-1/2 summand with weights {0, −1}, which is not scalar.
  - For l even, End(E_ss,F_{p^l}) ⊗ Q_p = D_p (quaternion), and D_p ⊗ B(F_{p^l}) ≅ M_2(B(F_{p^l})). So C_π^big contains GL(M_{1/2}[1/p]), and μ̃ is not central in it.
  - Hence "μ̃_1, μ̃_2 commute" is unsupported. The rest of the proof is fine, given commutation.
- Status of the theorem:
  - PEL type: true for a different reason. With infinite prime-to-p level, the O_B-action is determined by its action on T^{(p)}(A) through η. So 𝒩 → M is injective on geometric points, and F6 then finishes the argument.
  - General Hodge type: one needs the crystalline tensors t_{α} at y to be determined by the image point in M. This is not shown here.
  - External, from memory, low confidence: later work (Y. Xu, on normalization in integral models of Hodge type) shows the closure of Sh in the Siegel model is already normal, which would imply 7.4.1 for all p.
- Suggested fix:
  - Repair route: prove that the tensors t_{1,α} and t_{2,α} on M̃_0 coincide. Then G̃_1 = G̃_2 and 6.5.3(a) applies inside one C_π.
  - Otherwise, restrict 7.4.1 to PEL type, or cite an external closedness result.
- Lean relevance: none (ABSENT). Do not use 7.4.1 as a hypothesis without one of these repairs.

### ST-7-F3: π ∈ C_π is not justified in 6.5.3
- Location: `GST_src/ST.tex:2574`.
- Statement: 6.5.3 (proof of 1.6.3(a)).
- Class: GAP, fillable. Confidence: high. Impact: affects M1 path (1.6.3(a)); fillable, so the conclusion stands.
- Claim: "C_π … normalizes F̃^1[1/p]. Thus επ is the crystalline realization of an endomorphism of Ã".
- Argument:
  - C_π is the *identity component* of the centralizer of π in G̃. It need not contain π, so "C_π normalizes F̃^1" does not give "π normalizes F̃^1".
  - Direct fix: π = φ̃^l commutes with φ̃ and fixes the t̃_α. So π ∈ G̃ preserves the slope decomposition, i.e. π ∈ L^0_{G̃_{W(k_1)}}(φ̃)(B(k_1)). Since the lift is U-canonical, L^0 ≤ P̃ (1.4.3(b)), so π normalizes F̃^1[1/p]. π is integral on M̃, so it is an endomorphism of (M̃, F̃^1, φ̃).
  - Alternative fix: enlarge k_1 so that π ∈ Z^0(C_π), as done later in 6.5.5. This is possible because some power π^m generates a torus whose centralizer is connected.
- Further checks, all OK:
  - Lie(C_π^big) is B(k_1)-spanned by φ̃-fixed elements. This follows from Galois descent alone (φ̃^l acts trivially on the centralizer), without needing [Ta2].
  - The p = 2 factor ε = 4 is handled as elsewhere in ST.
  - G̃_A ≤ C_π, property (a), and torus MT ⇒ CM are all correct.
- Lean relevance: `canonicalLift_hasCM` encodes a true statement; no change needed.

### ST-7-F4: hidden change of s and an ambiguous w_0 in Condition W
- Location: `GST_src/ST.tex:2597` and `:2604–2607`.
- Statements: 6.5.5, Condition W.
- Class: MINOR. Confidence: medium. Impact: local only (1.6.3(c),(d)).
- Claim 1: "By enlarging k_1 and k_0 we can assume … t = 1", with s unchanged.
  - From p^sΠ^t lifting one gets (p^sΠ^t)^m = p^{sm}Π^{tm}. Dividing by p^{s(m−1)} is not allowed: the specialization cokernel can have p-torsion (Gross's quasi-canonical lifts).
  - So s must become sm (s = 0 stays 0).
  - This is harmless: (31c) only uses "normalizes", which is scale-invariant, and axiom (i) can be stated with the new s. The statement of W should say "and of s" next to "and of t".
- Claim 2: w_0 in axiom (ii) is not uniquely determined by m_0 and T_π, since the Bruhat-type decomposition m_0 = w_0 n_0′ p_0 is not unique.
  - W must be read existentially over the decomposition. This reading is consistent with 6.5.6 and 6.5.7.
- Lean relevance: none.

### ST-7-F5: inverted centralizer statement in 6.5.7
- Location: `GST_src/ST.tex:2616`.
- Statement: 6.5.7.
- Class: MINOR. Confidence: high. Impact: local only.
- Claim: "Thus w_0^{-1}S_π w_0 centralizes n_0′".
- Argument:
  - What the argument gives is n_0′ ∈ w_0^{-1}S_π w_0. It commutes with the w_0^{-1}s_i w_0 and is unipotent, so it lies in the identity component.
  - Axiom (ii) then makes Z^0(C_π) centralize n_0′. Since μ factors through Z^0(C_π) and acts on Lie(N_0) by a non-trivial weight, n_0′ = 1.
  - The conclusion (31f) and the rest of the proof are correct.
- Lean relevance: none.

### ST-7-F6: the reduction step in 7.4.1 omits the preimage and finiteness argument
- Location: `GST_src/ST.tex:2731`.
- Statement: 7.4.1.
- Class: GAP, fillable. Confidence: high. Impact: local only.
- Claim: a formal immersion at every point plus a closed embedding on generic fibres means "we only have to show that 𝒩^O → M is injective on F-valued points".
- Argument:
  - Unramified and injective does not imply locally closed. The normalization of a nodal curve with one preimage of the node removed is a formal immersion everywhere and injective, but not an immersion.
  - Fill: 𝒩 → M_{O_(v)} is finite (cf. ST 6.2.7 proof, citing [Va3 3.4.1]). By 1.6.1(b), Sh-ordinarity depends only on the Newton polygon of the abelian variety, so 𝒩^O is the full preimage of an open U of the Zariski closure. A finite, unramified, universally injective map is a closed immersion.
- Lean relevance: none.

### ST-7-F7: typos and notational slips (none affects truth)
- Class: MINOR. Confidence: high. Impact: local only.
- 6.5.1, line 2555: "Diuedonné".
- 6.5.3:
  - "fixes t_α" should be t̃_α.
  - "G_{A,B(k̃_1)}" should be G_{A,B(k_1)}.
  - "μ_{A_C}: G → …" should be G_m → ….
  - "M⊗C/F^{0,1}" should be M⊗C/F^{1,0] (6.5.7 has it right).
- 6.5.5:
  - "u′_{0,u}" should be n′_{0,u}.
  - The letter s is used both for s ∈ {0,1} in the J_0-uniqueness remark and for the s of Theorem 1.6.3(c).
- 7.1.3: "(cf. Proposition 7.1.1)" for the existence of a supersingular factor should point to the opening paragraph of §7.1 (slopes ⊂ {0,1} iff q = 1).
- 7.2.1:
  - "(gφ)^{-1}(M) = φ^{-1}(g(M))" should be φ^{-1}(g^{-1}(M)).
  - "Ker(G_{W(k)}(W(k)) → …)" should use G̃.
  - The phrase "up to Ker-multiples of φ_1 and g" is loose. Modifying j_0 by ĝ = 1 + p^n u works, and the p^n-errors stay ≡ 1 mod p^n under conjugation by the integral element φĝφ^{-1}.
- 7.2.2:
  - "Ker(χ_0) is a reductive subgroup scheme of G_m" should be "of C_{0,Z_p}". It is connected: it is the centralizer of a torus in the connected group G̃^0 of 6.1.4.
  - χ_0(c_0) should be δ_0^{-1}, depending on the convention.

### ST-7-F8: Hodge cycles on A_C defined over B(k) is asserted without proof
- Location: `GST_src/ST.tex:2559`.
- Statement: 6.5.2.
- Class: GAP, fillable. Confidence: medium. Impact: local only.
- Claim: all twist-free Hodge cycles on A_C are pull-backs from A_{B(k)} "as A has level s structures for all s".
- Argument:
  - No proof is given.
  - Fill: Galois acts on the Q-span of Hodge cycles through a finite group [De5 2.9]. It acts on twist-free tensors over T_l by elements ≡ 1 mod l^s, up to scalars, which act trivially on weight-0 tensors. Serre's lemma (a finite-order element ≡ 1 mod l^s, with l^s > 2) then forces trivial action.
  - The later paragraph (unramified descent to B(k_1) via Néron–Ogg–Shafarevich) is correct and is the part actually used.

### ST-7-F9: missing dominance argument in Lemma 7.1.2
- Location: `GST_src/ST.tex:2649`.
- Statement: 7.1.2.
- Class: GAP, fillable. Confidence: high. Impact: local only.
- Claim: "μ_0 factors through Z^0 iff P^+_{G}(φ_0) = G".
- Argument:
  - The direction ⇐ is the one used, and it is not automatic: Mazur's inequality alone does not give it.
  - Fill: B_0 is defined over Z_p and μ_0 is B_0-dominant (1.5.2(b)). So the Newton cocharacter ν = (1/q)Σσ^i(μ_0) is dominant, and ⟨α,ν⟩ = 0 for every simple root α forces ⟨α,σ^iμ_0⟩ = 0 for all i, i.e. μ_0 central.
  - The same dominance argument underlies "slopes only 0 and 1 iff σ(μ_0) = μ_0 iff q = 1" in §7.1. That step is fine, since E_v is unramified in a standard Hodge situation.

### ST-7-F10: conjugating T^ω in 7.5.1 requires adjusting h
- Location: `GST_src/ST.tex:2750`.
- Statement: 7.5.1.
- Class: GAP, fillable. Confidence: medium. Impact: local only.
- Claim: replace T^ω by a G^ad(Z_(p))-conjugate so that X^ω = X.
- Argument:
  - The isomorphism h must then be changed so that it still carries T_0^ω onto the new torus.
  - Fill: T^ad(Z_p) → H^1(Z_p, Z(G)) is surjective, since H^1(Z_p, T) = 0. So G^ad(Z_p) = Im(G(Z_p))·T^ad(Z_p), and the conjugate equals gT^ωg^{-1} for some g ∈ G(Z_p). Replace h by gh.
  - The remaining steps are plausible and consistent with §4.3.5: the ℝ-rank-1 torus via [Ha 5.5.3], the CM-type h^ω, k(v^ω) = F_{p^3}, the standard PEL situation, and the inner isomorphism by Lang in T_0.

## Per-statement table

| Id | Verdict |
|---|---|
| 6.5 | OK (overview) |
| 6.5.1 (proof of 1.6.2) | OK. Uniqueness of the isoclinic decomposition is automatic, since Hom between isocrystals of distinct slopes is 0. Typo in F7. |
| 6.5.2 | OK, with F8. The descent to W(k_1) uses n_y < ∞ and Fact 6.3.4 correctly. |
| 6.5.3 (proof of 1.6.3(a)) | OK modulo F3 (fillable); typos in F7 |
| 6.5.4 (proof of 1.6.3(b)) | OK. For p ≥ 3, M/4M = 0, so the hypothesis is vacuous and 1.2.1(b) applies. |
| 6.5.5 (Condition W) | OK modulo F4. The Bruhat step works because T_π ⊂ C_π ⊂ L^0 ⊂ P̃ and G = ∪_w w·N_0·P̃. |
| 6.5.6 | OK (with the existential reading of w_0, F4) |
| 6.5.7 (proof of 1.6.3(c)) | OK modulo F5 |
| 6.5.8 (proof of 1.6.3(d)) | OK. The splitting D_{z_0} = D_00 ⊕ D_01 comes from idempotents of Z_p[e] in End(D_{z_0}). Fact 2.8.1(b) applies: D_01 is connected and D_00^t is connected. |
| 7.1 (slopes of 𝔑_0) | OK (dominance argument implicit, F9) |
| 7.1.1 | OK. For p = 2, "isogenous" matches the Serre–Tate parameter q ∈ μ_{2^∞}. |
| 7.1.2 | OK modulo F9 |
| 7.1.3 | OK (wrong cross-reference, F7) |
| 7.2 | OK (definitions) |
| 7.2.1 | OK. (a) and (b) checked step by step; slips in F7. |
| 7.2.2 | OK. λ′ = δλ because the fixer of the v_α is G ⊂ GSp. Slips in F7. |
| 7.3 | OK (heading) |
| 7.3.1 | OK |
| 7.3.2 | OK (checked from memory against Pink's classification) |
| 7.3.3 | F1 (ERROR in the q = 2q_0 formula). The q = q_0 case and the "p-rank 1 iff" claim are correct. |
| 7.3.4 | OK (multiplicity r·C(q,l)/2^{q−1} verified) |
| 7.4 | OK (heading) |
| 7.4.1 | F2 (ERROR in the proof; theorem open in general, true for PEL) and F6 (GAP) |
| 7.5 | OK, relying on 4.3.5 (not re-checked) |
| 7.5.1 | OK modulo F10 |
| 7.5.2 | not checked (a remark extending 7.5.1 to SL_2^m; relies on 4.3.5) |

## Cross-chunk notes

- **ST-5/ST-6:** §6.5 relies on the "functorial aspects of [Wi, p. 513]": the canonical split cocharacter fixes every φ-invariant tensor in F^0, for *all* Hodge cycles (index set J^1), not only J. It also relies on Prop. 6.4.6 (finiteness and existence of lifts for p = 2) and on Prop. 6.2.7(c) (i_1 is a closed embedding). These should be confirmed there.
- **ST-9:** 1.6.6 claims W is "easy to see" to be necessary, and that W holds at Sh-ordinary points via the proof of 9.6.4. Check this against the existential reading of w_0 and the change of s (F4).
- **ST-2:** §1.9 cites 7.4.1. Its use should be flagged as resting on a broken proof (F2) except in PEL cases.
- **ST-8:** 8.2.2 uses 1.6.3(a). That use is safe (F3 is fillable).
- **INDEX.md, row for 1.6.2:** it describes the theorem as "Sh-ordinary … unique Sh-canonical lift", but the theorem is about U-ordinary points and U-canonical lifts, with n_y ∈ ℕ only (not 1) for p = 2 with integral slopes.
