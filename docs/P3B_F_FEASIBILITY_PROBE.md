# P3B-F feasibility probe: Faltings integral comparison

Date: 2026-08-21
Roadmap: `docs/VASIU_FULL_FORMALIZATION_ROADMAP.md`, P3B-F
Status: **probe complete; P3B-1 not started**

The prerequisite inventory is now also source-facing Lean in
`RequestProject/Vasiu/P3BFFeasibilityBoundary.lean`, with focused coverage in
`P3BFFeasibilityRegression.lean`.  It carries actual abelian/torsion/
`p`-divisible/Messing inputs and the explicit degree range, but no comparison
map or comparison conclusion.
The finite-locally-free torsion statement is derived from the actual `[p]`
isogeny theorem rather than stored as a redundant conclusion field.
The `p`-divisible carrier is likewise source-constructed at the use site;
there is no independently chosen carrier plus equality witness.

## Target statement

For a positive-dimensional abelian scheme `A/S` in the mixed-characteristic
setting selected by the roadmap, compare the crystalline/Dieudonné realization
of `A[p^n]` with the relevant étale (or Tate-module) realization in degrees
`i ≤ 2(p-2)`.  The comparison must be stated with explicit base, prime,
finite-level, and functoriality parameters; it must not be a conclusion field
of a caller-supplied `GST` record.

## Prerequisites visible in the current tree

1. **Carrier:** a positive-dimensional `AbelianSchemeCore`, including a
   non-trivial `HodgeFiltration` and the finite-locally-free torsion theorem.
   Current `Crystalline/Examples.lean` supplies only the trivial
   zero-dimensional object.
2. **Crystalline side:** the existing PD-thickening, Dieudonné, universal
   vector-extension, filtration, and Witt-basis carriers in `Crystalline/`.
3. **Étale side:** a genuine finite-level étale realization and transition
   maps, rather than the current abstract `p`-divisible placeholders.
4. **Comparison input:** a narrowly stated Faltings/MM comparison theorem,
   including hypotheses on the base, residue characteristic, torsion level,
   and degree range.
5. **Compatibility:** base change, Frobenius/filtration compatibility, and
   the exact tensor/realization maps consumed by P3B-1 and GST.

Items 1, 3, and 4 are not discharged by the current interfaces. In
particular, importing a theorem with the comparison as a proposition field
would recreate the conclusion-equivalent boundary that P2A removed.

## Kill criterion and decision

The prerequisite inventory is already outside a two-round implementation
slice because item 1 requires a new positive-dimensional abelian-scheme
carrier, while item 4 is an external comparison theorem with no existing
Mathlib carrier.  Per the roadmap kill criterion, do **not** begin a broad
P3B-1 formalization. Re-plan that package around a narrowly source-indexed
`STANDARD_IMPORT` after P3B-0, retaining the existing crystalline interfaces
as consumers of that import.

This probe makes progress without asserting a false completion: P3B-0 and
P3B-1 remain open, and the current branch’s compiled checks continue to cover
only the already-implemented interfaces.
