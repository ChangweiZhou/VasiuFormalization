# Thesis Source Request (narrow, non-OCR)

**Policy.** The original Vasiu thesis is a scanned, non-LaTeX document and is
treated as **unavailable** to this formalization effort. We do **not** OCR it,
transcribe it, infer statements from image recognition, or add any
PDF-processing dependency. This file lists *only* the exact thesis material that
will be needed for the Hodge-type branch, so that a human can later supply a
curated digest (`THESIS_HODGE_KERNEL.md`). Until that digest exists, the
Hodge-type branch is not attempted, and only the following sources are used:
`Vasiu_integral_models_streamlined.tex`, the extracted `Va2_2003.tex`
(`arXiv-math0307098v1.gz`), the 2008 survey source, `GST_src/ST.tex`, and the
existing project ledgers/audits.

**Source precedence** (once a curated digest arrives): (1) visually verified
curated thesis statement; (2) later LaTeX version of the same argument;
(3) Moonen's objection/clarification; (4) streamlined exposition. Record
discrepancies rather than silently choosing one.

For each requested item: *desired statement*, *objects/notation*, *expected
thesis section*, *corresponding later LaTeX source (if any)*, *exact information
Lean will require*.

---

## 1. Hodge-type existence theorem and condition (∗)

* **Desired statement.** The integral canonical model of a Hodge-type Shimura
  variety exists (under the good-reduction / residue-characteristic hypotheses),
  characterized by the Néron–Ogg–Shafarevich-type extension property; and the
  precise form of the auxiliary condition (∗) on the reductive group / lattice.
* **Objects/notation.** Shimura datum `(G, X)`, reflex field, hyperspecial level,
  the tensor `(s_α)` cutting out `G`.
* **Expected thesis section.** Main theorem of the integral-model chapter.
* **Later LaTeX source.** `Va2_2003.tex` main theorem; streamlined `.tex`.
* **Lean needs.** Exact hypotheses and the exact extension-property conclusion,
  stated over the DVR/Witt base.

## 2. Well-positioned tensor families

* **Desired statement.** Definition of a well-positioned family of tensors and
  its basic stability properties.
* **Objects/notation.** Tensor family `(t_α) ⊂ T(M)` in mixed tensor spaces of a
  lattice/module `M`; the stabilizer condition.
* **Expected thesis section.** Tensor-formalism section.
* **Later LaTeX source.** `Va2_2003.tex` tensor definitions.
* **Lean needs.** The exact predicate (a `structure`/`Prop`) with all closure
  conditions.

## 3. Construction of the integral tensor stabilizer

* **Desired statement.** The scheme-theoretic stabilizer of a well-positioned
  tensor family is a reductive group scheme over the base.
* **Objects/notation.** `Stab(t_α) ⊂ GL(M)` over the DVR.
* **Expected thesis section.** Group-scheme construction.
* **Later LaTeX source.** `Va2_2003.tex`.
* **Lean needs.** Input/output types of the stabilizer construction and the
  reductivity conclusion (may be an external package).

## 4. Crystalline-integrality of the Hodge cycles

* **Desired statement.** The Hodge cycles are crystalline and integral (the de
  Rham / crystalline comparison sends them to integral tensors).
* **Objects/notation.** Crystalline comparison isomorphism; Hodge cycles `s_α`.
* **Expected thesis section.** Crystalline-comparison section.
* **Later LaTeX source.** `Va2_2003.tex`; Faltings comparison as external input.
* **Lean needs.** The exact integrality statement (external theorem package).

## 5. Cocharacter lifting over divided-power thickenings

* **Desired statement.** A cocharacter lifts along a divided-power (PD)
  thickening, compatibly with the tensors.
* **Objects/notation.** PD thickening `S ↠ S/I` with `I` PD-ideal; cocharacter
  `μ`.
* **Expected thesis section.** Deformation/PD section.
* **Later LaTeX source.** `Va2_2003.tex`; SGA 3 conjugacy as external input.
* **Lean needs.** The lifting statement (existence + tensor-compatibility).

## 6. Tensor-preserving deformation ring

* **Desired statement.** The functor of tensor-preserving deformations is
  pro-representable by a smooth ring, with an explicit tangent description.
* **Objects/notation.** Deformation functor `Def_{(s_α)}`; universal ring.
* **Expected thesis section.** Deformation-theory section.
* **Later LaTeX source.** `Va2_2003.tex`; Faltings deformation as external input.
* **Lean needs.** The representability + smoothness statement.

## 7. Tangent-space calculation

* **Desired statement.** The tangent space of the tensor-preserving deformation
  functor is identified with a specified Lie-algebra / cohomology group of the
  expected dimension.
* **Objects/notation.** `t_{Def} ≅ H^1(..., Lie G)` (or the filtered piece).
* **Expected thesis section.** Tangent-space computation.
* **Later LaTeX source.** `Va2_2003.tex`.
* **Lean needs.** The exact isomorphism / dimension count.

## 8. Completed-local-ring comparison

* **Desired statement.** The completed local ring of the integral model at a
  point is isomorphic to the completed local ring of the deformation space (the
  local model comparison).
* **Objects/notation.** `\hat{O}_{model,x} ≅ \hat{O}_{Def}`.
* **Expected thesis section.** Local-structure section.
* **Later LaTeX source.** `Va2_2003.tex`.
* **Lean needs.** The exact ring isomorphism statement.

## 9. Final formal-smoothness and extension-property deduction

* **Desired statement.** Formal smoothness of the integral model, and the
  deduction of the Néron-type extension property from it.
* **Objects/notation.** Formal smoothness; extension property over DVRs.
* **Expected thesis section.** Concluding section.
* **Later LaTeX source.** `Va2_2003.tex`; streamlined `.tex`.
* **Lean needs.** The exact implication `formal smoothness ⇒ extension property`.

---

*This request is deliberately short and functional. It does not reproduce the
thesis. No thesis passage is quoted or paraphrased from image recognition.*
