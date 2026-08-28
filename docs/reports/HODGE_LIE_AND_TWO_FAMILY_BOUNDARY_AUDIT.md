# Hodge Lie and two-family boundary audit

This audit records the boundary exposed after constructing the raw equations from actual supplied mixed tensors.

## Proved already

* the actual underlying linear Leibniz action on supplied mixed tensors;
* the common-kernel submodule;
* the quotient-by-parabolic-variation theorem;
* the tangent/cotangent/completed-local pipeline.

## Not yet proved at this checkpoint

* bracket compatibility of the induced action;
* closure of the tensor stabilizer under the Lie bracket;
* identification of the low-degree admissible stabilizer with the desired 𝔤;
* fixedness of the extra locus-defining tensors under 𝔤;
* integral reductivity of the schematic stabilizer;
* the Hodge-locus zero-locus theorem.

## Essential family distinction

Degree bounds apply only to the **admissible family**.  The tangent equations use the full **locus-defining family**, which is the disjoint union of the admissible family and an independent extra family.  In particular, `derivedTensorFamily.sum toricTensorFamily` is an explicit low-degree admissible candidate; it is not automatically the complete locus-defining family.
