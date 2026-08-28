> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Source ledger — the global ordinary-locus completion (monograph §§8.2.2–8.2.4)

This ledger records the precise inputs of the **global** completion of Vasiu's
tame going-up argument for the remaining noncompact `D_l^ℍ` cases, i.e. the chain

```
ordinary-locus density
  → Witt-vector lifts of ordinary points
  → generic points of those lifts lift to the normalized cover
  → local Kummer theorem  (VERIFIED here: §6.8.1 local slice)
  → local unramifiedness
  → purity of the branch locus
  → global pro-étaleness
  → smoothness and the extension property.
```

## Availability of the source

The task refers to Vasiu's *Generalized Serre–Tate Ordinary Theory*, §§8.2.2–8.2.4.
**That monograph is not among the files supplied to this repository.**  The two
attached archives are:

* `arXiv-math0307098v1.gz` = Vasiu, *Integral canonical models of Shimura
  varieties of preabelian type* (cited as `Va2_2003.tex` / [Va2]);
* `arXiv-0811.2970v2.gz` = Vasiu, *Three methods to prove the existence of
  integral canonical models of Shimura varieties of Hodge type* (cited [Va8] in
  its own text), whose §5–§6 and footnotes describe the ordinary-locus /
  ramification-ring method and refer the Serre–Tate ordinary theory to
  [Va7, Part I] and [Va8, Part II].

Consequently the entries below are stated at the level of the informal chain in
the task description and the references in the available papers.  **Correction:**
the generalized Serre–Tate monograph (`GST`) previously flagged as unavailable
**is** present as `GST_src/ST.tex` (`arXiv:math/0208216v4`); its §§8.2.2–8.2.4
subsection references are now cited with `ST.tex` line numbers, and the
sentence-by-sentence audit is in `GST_8_2_AUDIT.md`.  **No entry is claimed as
formalized on the basis of the local Kummer theorem alone.**

## Ledger

Legend for *Lean status*: **V** verified in `RequestProject.Verified`; **C**
conditional (explicit hypothesis in `RequestProject.Conditional`); **O** open
(precise statement only, `RequestProject.Open`); **—** not represented.

| # | Item | Source (as available) | Hypotheses | Proved / imported in source | Available in Va2 (2003)? | Lean status |
|---|------|-----------------------|------------|------------------------------|--------------------------|-------------|
| 1 | Definition of the relevant ordinary locus `𝒩^ord ⊆ 𝒩_{k(v)}` | [Va8] §6 (and [No] Cor. 3.8 for `𝒩^ord ⊆ 𝒩^s`); GST `ST.tex` §8.2.2 (Prop. 8.2.2, line 2883) | Hodge-type integral model `𝒩`, prime `p`, place `v` | definitional, imported from Serre–Tate theory | partially (the ordinary locus is used, not developed) | **O** (abstract predicate only) |
| 2 | Zariski density of `𝒩^ord` in every relevant component | [Va8] §6(iii): "the ordinary locus of `𝒩_{k(v)}` is Zariski dense" (for Type III / `D_l^ℍ`) | reductive `G_{ℤ_p}`, suitable Type III datum, `E(G,X)=ℚ` | imported (GST `ST.tex` §8.2.2 for the general statement) | no | **O** |
| 3 | Witt-vector-valued lifts of ordinary points | [Va8] §5.4; Serre–Tate canonical lift; GST `ST.tex` §8.2.3 (Cor. 8.2.3, line 2887) | ordinary point `x ∈ 𝒩^ord(k̄(v))` | proved via Serre–Tate ordinary theory | no | **O** |
| 4 | Generic points of these lifts lift to the normalized cover `𝒩₁` | [Va8] §6, "(CL)"; GST `ST.tex` §8.2.3 (Cor. 8.2.3, line 2887) | the lift of item 3; component-lifting datum | imported/proved case-by-case (starred cases) | no (starred) | **C** (`Conditional.ComponentLifting`, and `hCL_generic` of the local model) |
| 5 | Application of the local Kummer theorem (`b^ℓ = u π^a`, `0≤a<ℓ` ⇒ `a=0`, residual cover finite étale) | `Va2_2003.tex` §6.8.1 | DVR `R = V₀`, uniformizer `π=p`, unit `u`, `ℓ` prime-to-`p` a unit, a generic lift over `Frac(R)` | proved in Va2 §6.8.1 | **yes** | **V** (`Verified.local_kummer_going_up`, `generic_kummer_root_forces_exponent_zero`, `kummerAlgebra_isEtale_of_exponent_zero`) |
| 6 | Purity of the branch locus | [Va8] §2/§4; Zariski–Nagata purity; GST `ST.tex` §8.2.4 (line 2893) | finite cover unramified in codimension ≥ 1, regularity of base | imported (SGA / purity) | yes (used) | **C** (input to `tame_going_up_of_density_purity_and_descent`) |
| 7 | The finite map is pro-étale over an open-and-closed subscheme | [Va8] §6 "(GU)"; GST `ST.tex` §8.2.4 (line 2893) | items 5–6 | proved from purity + finite étaleness | yes (statement) | **C** |
| 8 | Smoothness and the extension property of `𝒩₁` | [Va8] §6 "(GU)" ⇒ ICM; `Va2_2003.tex` §2.2 EP | item 7, pro-étale invariance of EP/smoothness | proved | yes | **C** (`smooth_of_unramified`, `ep_of_unramified`) |
| 9 | Application to the remaining noncompact `D_l^ℍ` cases (`l ≥ 4`) | [Va8] §6(iii) footnote 4; [Va2] §6.8.6 (starred); GST `ST.tex` §8.2.4 (line 2893) | items 1–8 for Type III / `D_l^ℍ` | claimed complete in monograph; starred in Va2 | no (explicitly starred) | **O** (`Open.componentLifting_noncompact_DlH`) |

## Summary

* Exactly one link of the global chain — item 5, the local Kummer/étale mechanism
  of `Va2_2003.tex` §6.8.1 — is **formally verified** here, over concrete rings.
* Items 1–3, 9 are **open** (precise statements only); items 4, 6–8 are
  **conditional** (explicit named hypotheses).
* The local Kummer theorem being proved does **not** make the global chain
  formalized: items 1–4 and 6–9 remain unformalized, and the monograph text that
  would pin down the subsection numbers `§8.2.2–8.2.4` is not available in this
  repository.
