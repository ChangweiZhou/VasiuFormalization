# Hodge two-tier Lie tensor final audit

## Proved in Lean in this round

* the tensor and mixed-tensor infinitesimal actions respect Lie brackets;
* the common annihilator of a supplied mixed-tensor family is a Lie subalgebra;
* the stabilizer of a disjoint union is the intersection of stabilizers;
* a low-degree family recovering 𝔤 plus extra 𝔤-fixed tensors gives a full locus family whose stabilizer is still 𝔤;
* the degree bound is required only for the admissible family;
* the existing tangent/cotangent/completed-local pipeline can use the full locus family while the reductivity certificate remains attached to the admissible family.

`HodgeMixedTensorActionComparison` remains a one-family compatibility layer.  `HodgeTwoTierTensorComparison` is the preferred source-faithful interface.

## Still primitive Vasiu-specific geometry

* construction of the actual projector, Killing tensor, inverse Killing tensor, and toric idempotents;
* proof that the admissible family recovers the desired integral Lie algebra;
* proof of smooth reductivity of its schematic stabilizer;
* construction and G-invariance of the extra locus-defining tensors;
* proof that the Hodge locus is cut out by the full family;
* geometric Kodaira–Spencer injectivity;
* construction of the slice and theta.

## Important nonclaim

Lie-algebra closure does not prove that the schematic stabilizer is smooth, flat, or reductive.  The explicit degree-four derived/toric family is not automatically the complete locus-defining family.
