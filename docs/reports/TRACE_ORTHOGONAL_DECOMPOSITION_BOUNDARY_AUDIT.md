# Trace-orthogonal decomposition boundary audit

This audit concerns the first algebraic paragraph of Proposition
`prop:lie-recovery` in `Vasiu_integral_models_streamlined.tex`.

## Boundary before this round

### Already proved

- A supplied complement gives a projector.
- A supplied perfect pairing on the summand gives `B` and `Bstar`.
- The operator inverse identities `Bstar.comp B = projector` and
  `B.comp Bstar = dualProjector`.

### Still primitive before this round

- The complement itself.
- The assertion that it is the trace-orthogonal complement.
- The derivation of the projector from perfect restriction of the ambient trace
  pairing.

### Still outside this round

- Construction of the actual trace pairing on `End_R(M)`.
- Proof that it is perfect for finite projective/free `M`.
- Proof that the supplied summand is the actual integral Lie algebra.
- Proof that the second supplied pairing is the actual Killing form.
- Finite-projective realization as degree-four mixed tensors.
- Root-`sl₂` and schematic reductivity.

Until those source-specific constructions are formalized, the words “trace”
and “Killing” refer to supplied compatible pairing equivalences.  In
particular, the generic trace-restriction theorem does not define matrix trace,
and the Killing input is not constructed from a Lie bracket.

## Proved in Lean in this round

- Perfect restriction of an ambient pairing produces a canonical projection.
- Its kernel is the oriented orthogonal complement: the left orthogonal for
  `x ↦ ambientPairing x`.
- The summand and orthogonal complement are complementary.
- The existing direct-summand operator package is derived from that
  decomposition.
- The existing dual projector is literally the dual map of the ambient
  projector.
- Trace-perfectness and Killing-perfectness are kept as distinct inputs.

The retraction-to-complement library API is available as
`LinearMap.isCompl_of_proj`, so no custom construction of the decomposition
was needed.  The decomposition equivalence is obtained from
`Submodule.prodEquivOfIsCompl` through the existing direct-summand package.

## Still primitive source-specific geometry

- The actual trace pairing on `End_R(M)`.
- Its perfection and perfect restriction to `𝔤_R`.
- The actual Killing pairing and its perfection.
- Integrality on arbitrary enveloping lattices.
- Finite-projective mixed-tensor realization.
- Root-`sl₂` and reductive group-scheme recovery.

## Important nonclaims

- The ambient pairing need not be symmetric in the generic theorem.
- The supplied Killing equivalence is not constructed.
- Orthogonal decomposition and a perfect Killing form do not by themselves
  prove integral reductivity.
- No finite-projective tensor–Hom conversion is attempted here.
