# Indexed Hodge Tensor Family — Audit

This iteration advances the formal boundary for Lemma `lem:tangent` and
Proposition `prop:completed-local` of `Vasiu_integral_models_streamlined.tex`.

## Proved in Lean

- An indexed family of linearized Hodge-tensor equations combines into one
  linear map to the dependent product of the individual targets.
- The kernel of that simultaneous equation is the intersection of the
  individual kernels.
- If every equation annihilates the Siegel parabolic, the simultaneous equation
  does as well.
- If the common prequotient zero locus is `𝔤 + 𝔮`, the descended quotient
  equation has kernel equal to the image of `𝔤 → 𝔥/𝔮`.
- If the actual Kodaira–Spencer range is cut out by that family, its exact range
  is the Lie image.
- With the existing transverse-slice compatibility, the actual tangent map is
  bijective and the cotangent map is surjective.
- The existing Cohen–Nakayama and equal-Krull-dimension pipeline then gives the
  completed-local algebra equivalence.

The preferred boundary is now `LinearizedTensorFamilyData`,
`HodgeLocusTensorFamilyData`, and `HodgeTensorFamilyComparison`.  The older
single combined equation structures are derived compatibility layers.

## Still primitive source-specific geometry

- Construction of the crystalline/de Rham tensor family at the chosen point.
- Construction of each infinitesimal tensor equation from the tensor action and
  Hodge filtration.
- Proof that the common kernel of these equations is `𝔤 + 𝔮`, using smoothness
  of the integral tensor stabilizer.
- Proof that the Hodge-locus tangent is exactly their simultaneous zero locus.
- Construction and injectivity of the geometric Kodaira–Spencer map.
- Construction of the transverse formal slice and equation (6.4).

## Standard external inputs unchanged

- Complete-local Cohen–Nakayama surjectivity with residue-field control.
- Detection of smoothness of the original finite-type local algebra from its
  power-series completion.
