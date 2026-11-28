# Stage-2 source check: consolidated review

Date: 2026-11-28. Repository branch `claude/amazing-pasteur-3gi1or`.

## Provenance

* Claude stage-2 chunk reports (complete): `stage2/VA3-7.md`, `stage2/ST-1.md`,
  `stage2/ST-2.md`.
* The remaining 13 Claude chunk checkers stopped at a usage limit and produced
  no reports; they were not restarted.
* The user supplied an external audit produced with Gemini covering all 16
  chunks. It is reproduced verbatim (local `file:///Users/...` links replaced
  by repository-relative paths) in `GEMINI_STAGE2_AUDIT.md`. It is model
  output and has **not** been independently verified as a whole; the spot
  checks below are the only independent confirmation.

## Spot checks of the Gemini audit against the TeX

| Claim | Check | Verdict |
|---|---|---|
| VA3-2-F2: Va3 3.2.3.2 b) ii) reduces "q is an isomorphism" to "q is an isomorphism in codimension 1" for proper birational q onto normal Z | `Va3_2003.tex` 1680: "As Z is normal, we need to show that q is an isomorphism. We just need to show that q is an isomorphism in codimension 1." The general implication is false (small resolution of the threefold node `xy = u(u-π)` over a DVR: smooth source, proper birational, isomorphism in codimension 1, not finite). | **Confirmed as a proof gap.** The conclusion of b) ii) (q finite) may still hold using the extra structure of `M^0/H_0`, but the printed reduction step is invalid. |
| Gemini §1: compact D_n^H case of Va3 6.4.1* is closed by GST 8.2.4; Claude VA3-7-F2: compact D_l^H case is not proved in Va3 (6.8.3 rests on the expectation 6.4.1.1 2)) | `ST.tex` 798 and 2893: GST 8.2 completes [Va3, 6.1.2*] for D_ℓ^H, ℓ ≥ 4, p ≥ 5, via density (1.6.1) and 1.6.3(a) feeding [Va3, 6.8.1, 6.8.2], with no projectivity input. | **Consistent.** Va3 alone leaves the gap; GST 8.2.4 closes it by a different route. |
| VA3-6-F1: Va3 6.2.3 proof asserts the open-closed `C'_p` over `E(G_1,X_1)_(p)` | `Va3_2003.tex` 4705–4716 contain the argument via components of the image of `Sh_{H_1}(G_1,X_1) → Sh_{H_2}(G_2,X_2)` and the stabilizer `𝓗`. | Located; the counterexample (toric kernel) was not re-derived here. |
| Streamlined note §7 (845–852) | The text asserts that "the case-by-case choice of the auxiliary cover in the type-A_l situation removes precisely this p-torsion alternative". | **Plausible overstatement**; Va3 handles it by the PEL step F route. Not verified further. |

## Consequences for the Lean formalization

1. **Va3 3.2.3.1 6)** (pro-étale descent of EP) is false. This was already known and
   is consistent with both audits. Lean status: removed from the public path
   (`TargetMSourceFaithful`); the legacy field `T :
   Va3CompactQuotientExtensionPropertyDescent` still encodes it. Gemini agrees it
   is not load-bearing in 3.2.4, 6.2.2, 6.2.3, 6.4.1* or 8.2.3. VA3-7 F3/F4 adds
   that the 6.4.1 proof mis-cites it where 6.2.2 B)–D) suffices.
2. **Va3 3.2.3.2 b) ii) / 3.2.12 Fact**: invalid reduction step (above). No Lean
   declaration cites 3.2.12. Do not encode b) ii) as a hypothesis without its
   extra structure.
3. **`Va3ExtensiblePairDescent`** (`Conditional/ExtensiblePairExtension.lean:89`)
   encodes 3.2.3.2 a) for *arbitrary* smooth `f` and *arbitrary* pro-étale `π`
   with EP. Source 3.2.3.2 a) is stated for `M → M/H_0` with `M` a smooth
   integral model of a Shimura variety and test schemes in the matching class.
   The Lean hypothesis is stronger than the source. Whether the general form is
   true needs checking (purity for finite étale covers plus stability of the test
   class under finite étale maps), or it should be restricted.
4. **Va3 6.2.3** (load-bearing for the transfer theorem): it needs the
   `O^{sh}_{(v_2)}` descent repair and a quasi-projectivity hypothesis (Gemini
   VA3-6-F1/F2). The Lean `Va3Lemma623SourceData` / transfer package should be
   reviewed against the repaired statement before it is discharged.
5. **Va3 3.4.1** (faithful flatness of the normalization in an arbitrary normal
   integral model) is false as stated (Gemini VA3-3-F1; ordinary-locus
   counterexample). Six Lean files cite 3.4.1; check that none assumes the
   general form.
6. **GST 8.2.1 and 8.2.2** need repairs: Chevalley's congruence-subgroup theorem
   for tori, and the inertia cocycle in place of a nonexistent `(T_1,{h_1})`.
   Lean takes these only as returned fields (see `INDEX.md`), so nothing false
   is proved, but discharging them needs the repaired statements.
7. **ST-1 F4/F5** (Claude): `lowerRegularFormallySmooth` encodes only condition (a)
   of GST Def. 1.5.3, and `GSTCanonicalLiftDensityData.canonicalLift` should be
   restricted to perfect-field-valued points.

## Overall assessment

Both audits agree that no error found invalidates the main theorems
(Va3 3.2.4, 5.1, 5.7.1, 6.2.2, 6.2.3, 6.4.1* with GST 8.2.4; GST 1.4.x, 1.6.x,
8.2.3, 8.2.4). The main-spine issues all have stated repairs. The genuinely
false statements (3.2.3.1 6), 3.2.3.2 b) ii) as argued, 3.4.1 in full
generality, 3.4.5.1 for |C| = p, and numerical bounds in 5.7.2.1, 5.8.4 and
6.6.5) are off the main spine or have narrower true forms. This is a model-based
review, not a certification. Items 3–5 above are the ones worth a human
referee's attention before the corresponding Lean hypotheses are discharged.
