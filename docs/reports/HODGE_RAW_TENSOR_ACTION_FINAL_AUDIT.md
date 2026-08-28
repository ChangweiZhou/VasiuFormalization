# Hodge raw tensor action final audit

This round moves the preferred formal boundary for Lemma `lem:tangent` and Proposition `prop:completed-local` of `Vasiu_integral_models_streamlined.tex` to indexed raw infinitesimal tensor actions.

## Proved in Lean in this round

- A raw infinitesimal action descends from `𝔥` to `𝔥/𝔮` after quotienting its target by the parabolic variation `ρ(𝔮)`.
- The kernel of that descended equation is the image of the raw stabilizer Lie algebra `ker ρ` in `𝔥/𝔮`; equivalently, the representative preimage is `ker ρ ⊔ 𝔮`.
- For an indexed family, the raw stabilizer is defined as the kernel of the simultaneous action and proved equal to the intersection of the individual kernels.
- From the raw Hodge-locus zero-locus and injectivity inputs, the exact Kodaira–Spencer range, tangent equivalence/bijectivity, cotangent surjectivity, and completed-local equivalence follow without a primitive `common_kernel_eq_tensorLie_sup_parabolic` field.

The old `LinearizedTensorFamilyData` route remains available for compatibility. It is not the preferred source-faithful boundary: its conclusion-bearing common-kernel field is absent from `RawTensorActionFamilyData` and `HodgeLocusRawTensorActionData`.

## Still primitive Vasiu-specific geometry

- Construction of the actual infinitesimal action of an endomorphism on the mixed tensor powers.
- Construction of the actual projector, Killing tensor, inverse Killing tensor, and toric idempotents.
- Proof that their stabilizer Lie algebra is the desired integral `𝔤`.
- Smooth reductivity of the schematic stabilizer.
- Proof that the Hodge-locus tangent is the zero locus of the quotient tensor equations.
- Geometric Kodaira–Spencer injectivity.
- Construction of the transverse slice and `theta`.

In particular, the carrier/degree files do not assert that their supplied tensors have these geometric properties.

## Standard external inputs unchanged

- Complete-local Cohen–Nakayama surjectivity.
- Completed-local detection of smoothness from the power-series completion.

The raw-action completed-local wrapper factors through the existing pipeline and does not duplicate these inputs or their downstream commutative-algebra arguments.
