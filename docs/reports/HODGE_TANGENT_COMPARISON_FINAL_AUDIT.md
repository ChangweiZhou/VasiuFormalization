# Hodge tangent comparison final audit

This audit concerns Lemma `lem:tangent` and Proposition `prop:completed-local`
of `Vasiu_integral_models_streamlined.tex`.

## Proved in Lean in this round

- A local ring homomorphism induces the actual covariant closed-point
  cotangent map `𝔪_R/𝔪_R² → 𝔪_S/𝔪_S²`.
- A bijective induced residue-field map supplies the scalar identification,
  without identifying the two residue-field types by equality.
- Two compatible linear identifications of the source and target cotangent
  spaces with one model force the cotangent map to be a linear isomorphism.
- This isomorphism supplies the explicit cotangent-surjectivity input required
  by the completed-local Cohen/Nakayama theorem.
- The resulting cotangent comparison constructs the
  `tangentMapSurjective` field of `HodgeCompletedLocalPresentation` and hence
  yields the completed-local algebra equivalence.

## Remaining Vasiu-specific geometry

- The tensor equations cut out exactly the Lie algebra `𝔤` inside the Siegel
  Lie algebra.
- Smooth reductivity of the integral stabilizer.
- Identification of the Hodge-locus tangent space with `𝔤_k/𝔭_k`.
- Identification of the chosen slice tangent space with the same quotient.
- Compatibility of `theta` with these identifications.
- Kodaira–Spencer injectivity.

These items are represented by the two concrete cotangent identifications and
their compatibility.  This audit does **not** claim that Lemma `lem:tangent`
has been geometrically proved from admissible tensors.

## Standard external inputs still present

- Complete-local Cohen/Nakayama surjectivity.
- Completed-local detection of smoothness of the original finite-type local
  algebra.

## API outcome

Pinned Mathlib already provides the genuine quotient module as
`IsLocalRing.CotangentSpace R`, an abbreviation for
`(IsLocalRing.maximalIdeal R).Cotangent`.  Therefore no quotient-free fallback
was necessary.  The natural map is semilinear over the induced residue-field
homomorphism before scalar transport; after transport along the derived
residue-field ring equivalence it is linear over the source residue field.
See `RequestProject/Scratch/ClosedPointCotangentAudit.lean` for the checked
API declarations and exact unavailable names.
