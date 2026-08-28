# Vasiu Lemma 3.1.6: derived group plus connected centre — source audit

## Scope and source status

This audit addresses the statement supplied for Vasiu Lemma 3.1.6 in the
corrected 2003 paper: for an integral domain faithfully flat over
`ℤ_(p)`, if the schematic closures of the derived group and the connected
central torus are reductive, then the schematic closure of the whole generic
reductive group is reductive.

The corrected paper itself is not present among the project sources.  Thus the
numbered proof steps below transcribe the source proof supplied with this task;
they are not represented as verbatim quotations from an unavailable file.
Likewise, the exact text of cited items 3.1.2.1(c) and 3.1.2.2(3) cannot be
checked from the available archive.  They remain named external source
obligations rather than being guessed.

## Sentence-by-sentence dependency table

| # | Source proof step | Formal status |
|---|---|---|
| 1 | Pass étale-locally and reduce to a reduced local base. | **Open standard geometric reduction.** Not needed by the abstract final assembly because its output is reflected in the subsequent split data. |
| 2 | Split the central torus and choose a split maximal torus in the derived closure. | **Open standard reductive-group theorem.** Encoded in the construction of the supplied character map. |
| 3 | Form `ρ : T_R × T_R¹ → GL(M)` by one inclusion times the inverse of the other. | **Represented at character-lattice level** by `SplitTorusCharacterMap`; construction from concrete group schemes remains open. |
| 4 | Diagonalize `ρ` into characters. | **Represented at character-lattice level.** The finite free character lattices are explicit fields of `SplitTorusCharacterMap`. |
| 5 | Describe the kernel as finite-flat-by-torus. | The finite-rank algebra is **proved** as `finite_characterCokernel_of_rationallyFullRank`; translation to a diagonalizable kernel is the exact interface `DiagonalizableKernelTheorem`. |
| 6 | Eliminate the torus part using zero-dimensional generic fibres. | **Reduced to denominator-clearing full rank** `RationallyFullRank`; construction of this witness from generic codimension zero is open. |
| 7 | Identify the kernel with `T_R ∩ T_R¹`. | **Exact named relation** `CharacterKernelIsIntersection`; proof for concrete group schemes is open. |
| 8 | Obtain the finite flat closure `C_R`. | Derived in `vasiu_lemma_3_1_6` from the verified finite cokernel, diagonalizable translation, and identified-kernel theorem. |
| 9 | Form `(T_R × G_R^{0,der}) / C_R`. | Abstract quotient object `DerivedCentreGeometry.quotient`; existence is part of the standard quotient interface. |
| 10 | Prove the quotient reductive. | Exact external theorem schema `StandardTheorems.quotientReductive`. |
| 11 | Prove the canonical map to the closure proper and fibrewise a closed immersion. | Exact external schemas `properCanonicalMap` and `fibrewiseClosedCanonicalMap`. |
| 12 | Use noetherian reduction, finiteness, and Nakayama to get a finite closed immersion. | Exact reusable schema `finiteClosed_of_proper_fibrewiseClosed`. |
| 13 | Use minimality of schematic closure and the common generic fibre to obtain an isomorphism and reductivity. | Exact schemas `closureMinimality` and `reductive_of_isomorphism`; assembled in `vasiu_lemma_3_1_6`. |

## Cited-source obligations

| Citation | Exact statement available in archive? | Treatment |
|---|---:|---|
| Vasiu 3.1.2.1(c) | No | **Left open.** Its exact statement must be transcribed from the corrected paper before replacing any interface. No statement is fabricated here. |
| Vasiu 3.1.2.2(3) | No | **Left open.** Its exact statement must be transcribed from the corrected paper before replacing any interface. No statement is fabricated here. |
| Finite central flat quotient exists | Not in Mathlib's group-scheme API | Imported as a sharply typed standard interface through `quotient` and the quotient theorem package. |
| Such a quotient of the torus/derived product is reductive | Not in Mathlib | `StandardTheorems.quotientReductive`. |
| Proper plus fibrewise closed immersion gives finite closed immersion in the stated setting | Not in Mathlib | `StandardTheorems.finiteClosed_of_proper_fibrewiseClosed`. |
| Minimality of schematic closure identifies the common-generic-fibre finite closed subgroup | Not in Mathlib | `StandardTheorems.closureMinimality`. |

## Verified character-lattice heart

For a homomorphism `f : X → Y` of finite-rank free abelian character lattices,
`RationallyFullRank f` is the denominator-clearing form of surjectivity after
rationalization:

```text
∀ y ∈ Y, ∃ n > 0, n y ∈ range(f).
```

The file `RequestProject/Verified/SplitTorusCharacterKernel.lean` proves:

```text
RationallyFullRank f
→ AddMonoid.IsTorsion (Y / range(f))
→ Finite (Y / range(f)).
```

This is the finite-generation/rank argument required by the split-torus
kernel step.  The translation from finite character cokernel to finite flat
diagonalizable kernel is kept as one exact external interface because affine
diagonalizable group schemes are absent from the available Mathlib API.

## Headline status

`DerivedCentreGeometry.vasiu_lemma_3_1_6` performs the requested logical chain
and assumes neither reductivity of the final closure nor that the canonical
map is already an isomorphism.  The result is therefore:

> **Moonen Problem 5.9.4 is reduced to the named standard group-scheme
> theorems above, with the split-torus finite-character-kernel heart verified
> internally.**

It is not described as fully internally formalized.
