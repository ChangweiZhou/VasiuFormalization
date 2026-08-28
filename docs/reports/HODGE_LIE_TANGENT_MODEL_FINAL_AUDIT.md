# Hodge Lie tangent model — final audit

This audit concerns Lemma `lem:tangent` and Proposition `prop:completed-local`
in `Vasiu_integral_models_streamlined.tex`.

## Proved in Lean

- The image of `𝔤` in the ambient quotient is canonically
  `𝔤/(𝔤∩𝔮)`.
- A transverse slice complement is canonically the same quotient.
- Compatible tangent identifications therefore make the actual tangent map an
  isomorphism.
- Linear duality converts this into bijectivity, hence surjectivity, of the
  actual cotangent map consumed by Cohen/Nakayama.  No finite-dimensional
  assumption is required for this tangent-to-cotangent bijectivity passage in
  the current formal proof: the pinned `LinearMap.dualMap_bijective_iff` holds
  over a field without one.
- The existing completed-local equivalence is consequently available through
  the Lie tangent comparison, without repeating the Cohen/Nakayama or
  equal-dimension arguments.

## Still primitive Vasiu-specific geometry

- The tensor equations define the submodule `TensorLie`.
- `TensorLie` is the Lie algebra of a smooth reductive integral stabilizer.
- The tangent space of the Hodge locus is the image of `TensorLie` in the
  ambient Siegel quotient.
- Kodaira–Spencer injectivity identifies the completed local tangent space with
  that Hodge-locus tangent space.
- The chosen formal slice has tangent `SliceLie` and is transverse.
- `theta` is compatible with these geometric identifications.

None of this tensor, reductive-group, or Kodaira–Spencer geometry is claimed to
have been proved here.  The production geometric boundary now records it via
`HodgeKodairaSpencerComparison`; its `HodgeLieTangentComparison` is derived,
not accepted as primitive source geometry.

## Standard external inputs unchanged

- Complete-local Cohen/Nakayama surjectivity.
- Completed-local detection of smoothness of the original finite-type local
  algebra.
