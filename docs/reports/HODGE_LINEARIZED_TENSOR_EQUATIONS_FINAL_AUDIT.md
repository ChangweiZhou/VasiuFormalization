# Linearized Hodge Tensor Equations — Final Audit

This audit records the formal boundary reached for Lemma `lem:tangent` of
`Vasiu_integral_models_streamlined.tex`.  It does **not** claim that the actual
crystalline tensor family has been constructed.

## Proved in Lean

- A linear tensor equation on the ambient Lie algebra that annihilates the
  parabolic descends to the ambient tangent quotient.
- If its prequotient kernel is `𝔤 + 𝔮`, then its quotient kernel is exactly the
  image of `𝔤` in `𝔥/𝔮`.
- If the Hodge-locus tangent is cut out by these equations, the exact
  Kodaira–Spencer range equality follows.
- The existing tangent, cotangent, and completed-local conclusions then follow
  without accepting the range equality directly.

The preferred production input is therefore
`HodgeLocusTensorEquationData` / `HodgeTensorEquationComparison`.  The older
`HodgeLocusTangentRangeData` / `HodgeKodairaSpencerComparison` remain derived
compatibility interfaces.

## Still primitive Vasiu-specific geometry

- Construction of the actual crystalline tensor family.
- Construction of the linearized tensor equation map from the infinitesimal
  action on those tensors and their Hodge filtrations.
- Proof that its prequotient kernel is `𝔤 + 𝔮`.
- Proof that the local Hodge locus tangent is exactly the kernel of those
  linearized equations.
- Construction and injectivity of the Kodaira–Spencer map.
- Smooth reductivity of the integral tensor stabilizer.
- Construction of the formal slice and theta.

## Standard external inputs unchanged

- Complete-local Cohen/Nakayama surjectivity.
- Completed-local detection of smoothness of the original finite-type local
  algebra.
