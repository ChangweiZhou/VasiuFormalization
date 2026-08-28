# Hodge Kodaira–Spencer range — final audit

This audit concerns Lemma `lem:tangent` and Proposition
`prop:completed-local` in `Vasiu_integral_models_streamlined.tex`.

## Proved in Lean

- An injective source tangent map whose range equals the image of `𝔤` in
  `𝔥/𝔮` canonically identifies the source tangent space with
  `𝔤/(𝔤∩𝔮)`.
- Compatibility of the actual `theta` tangent map in the ambient quotient
  implies the existing Lie-quotient tangent comparison.
- Cotangent surjectivity and the completed-local equivalence then follow
  through the existing pipeline.

## Still primitive Vasiu-specific geometry

- Construction of the Kodaira–Spencer map from the universal abelian
  deformation.
- Proof of its injectivity.
- Proof that the tensor equations make its range exactly the image of
  `TensorLie`.
- Construction of `TensorLie` as the infinitesimal stabilizer of the actual
  crystalline tensor family.
- Smooth reductivity of the integral tensor stabilizer.
- Construction of the slice chart and its tangent identification.
- Compatibility of `theta` with the ambient deformation maps.

In particular, neither Kodaira–Spencer injectivity nor the tensor range
equality is claimed to have been geometrically proved here.

## Standard external inputs unchanged

- Complete-local Cohen/Nakayama surjectivity.
- Completed-local detection of smoothness of the original finite-type local
  algebra.
