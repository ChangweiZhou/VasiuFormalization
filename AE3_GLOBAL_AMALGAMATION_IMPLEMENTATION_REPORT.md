# Corrected AE.3 global-amalgamation implementation

Date: 2026-08-14.  This report records Prompt 8 of the reduced-base AE.3
architecture inversion.

## The corrected global construction

`RequestProject/Conditional/AE3GlobalAmalgamation.lean` separates corrected
AE.3 §4.3.6 from the integral-domain fraction-field criterion of §4.3.7(3).
The new corrected endpoint has no fraction field, no generic Hopf ideal, no
contraction, and no `IsDomain R` hypothesis.

`INDTwoComponentData` carries the exhaustive two-component reduction together
with the Prompt-7 common ambient, reduced equality, and nilpotent-thickening
recovery theorem.  Its `overlapEquality` theorem derives the actual equality
over `R/(I_i+I_j)`.

`GlobalAmalgamationData` makes that equality load-bearing in the local descent
data, effectivity package, descent theorem, componentwise embeddings, and the
componentwise-to-global closed-embedding theorem.  The global group
`H_RPrime` is a definition: it is the effectivized affine group of this
amalgamation.  Smoothness and reductivity over `R` follow from the named
affine-group descent interface.

## Split from §4.3.7(3)

`AmalgamatedClosedEmbeddingData` is the reduced-base closed-embedding data
needed here.  It does not require an integral base or a fraction field.  The
legacy `AmalgamatedEmbeddingClosureData.toClosedEmbeddingData` projection
shows that the older §4.3.7(3) package is strictly stronger and remains a
separate reusable auxiliary.

## Final descent boundary and endpoints

`StrictHenselianDescentBoundary` is indexed by an actual integral closure over
`R0`, its localized comparison with `H0Prime`, and its global comparison with
the constructed `H_RPrime`.  The remaining external theorem explicitly
consumes faithful flatness, henselianity, separable closedness of the residue
field, and reductivity over `R`.

The new public blueprint endpoints are:

* `vasiu_corrected_AE3_reductive_closure_reduced_base`;
* `moonen_claim_5_9_2_corrected_reduced_base`.

Both conclude only the corrected reduced-base result.  Neither reattaches the
unrelated fraction-field contraction conjunct retained by the protected legacy
endpoints.

## Honest scope

The effectivity, smooth/reductive descent, componentwise-to-global closed
embedding, and strict-henselian descent steps remain named external theorem
interfaces.  The module constructs the dependency architecture and represented
objects; it does not claim first-principles proofs of those geometric results.
