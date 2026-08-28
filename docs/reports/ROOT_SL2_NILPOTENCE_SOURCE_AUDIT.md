# Root-`sl₂` nilpotence source audit

## Scope and source passage

This audit concerns the root-vector paragraph in the proof of Vasiu
Proposition 4.3.10(b), represented as Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex` (especially lines 454–491).  The source
bounds by `p` the dimensions of the irreducible summands obtained after
restricting the characteristic-zero representation to each root `sl₂`, and
then uses `x^p = 0` on the integral lattice.

## Completed implication

The formal chain now has the source's intended direction and does not transport
the characteristic-zero direct-sum decomposition to the lattice:

1. `RootSl2DecompositionData` gives an explicit finite decomposition over a
   characteristic-zero extension field into invariant irreducible summands. It
   records the actual `sl₂` triple, actual Lie action, intertwining linear
   equivalence, and each summand's dimension bound. It has no nilpotence field.
2. `IrreducibleRootSl2Nilpotence` is the smallest remaining external
   representation-theoretic theorem: on one irreducible characteristic-zero
   `sl₂` summand of dimension at most `p`, the raising operator has `p`th power
   zero. Mathlib supplies the primitive-vector formulas but not the complete
   classification/decomposition theorem.
3. `RootSl2DecompositionData.raising_pow_eq_zero` applies that theorem on each
   summand and uses the intertwining decomposition to prove the global
   generic-fibre equality.
4. `endomorphism_pow_eq_zero_of_faithfullyFlat` descends this equality from the
   extension field to the fraction field.
5. `endomorphism_pow_eq_zero_of_fractionField` descends from the fraction field
   to any torsion-free integral lattice. The finite-free specialization is
   `endomorphism_pow_eq_zero_of_fractionField_of_free`.
6. `RootVectorNilpotenceData.of_rootSl2DimensionBound` combines the integral
   root-vector endomorphism, prime and factorial-unit witnesses, generic
   decomposition, action identification, and these descent results. Its
   `rootVector_pow_p` field is proved internally.
7. The existing `rootOneParameter`, scalar-extension compatibility, additive
   law, and inverse law then apply without re-proving truncated-exponential
   algebra.

Thus the dimension-bound-to-integral-nilpotence arrow is verified **relative to
the precise irreducible `sl₂` classification theorem** and to caller-supplied
source data identifying the scalar-extended Chevalley root vector with the
raising action. The caller no longer supplies a filtration or nilpotence.

## Scalar-extension/descent hypotheses

The reusable descent theorem assumes exactly injectivity of
`m ↦ 1 ⊗ m`. Its two principal specializations use:

- faithful flatness for an arbitrary commutative extension; and
- torsion-freeness over an integral domain for extension to a fraction field.

No DVR, reducedness, noetherianity, or irrelevant geometric hypothesis occurs.
Finite freeness is only a convenient sufficient condition for torsion-freeness.

## Pinned Mathlib API audit

The pinned `Mathlib.Algebra.Lie.Sl2` contains `IsSl2Triple`, primitive vectors,
formulas for iterated raising/lowering action, and characteristic-zero finite
module lemmas. `Mathlib.Algebra.Lie.Representation` and the Lie-module API give
`LieModule.toEnd`; tensor-product APIs give functorial scalar extension and
power compatibility. Mathlib does not provide a theorem classifying every
finite-dimensional characteristic-zero `sl₂` module as a finite direct sum of
irreducibles, nor the exact irreducible dimension-to-raising-nilpotence theorem
used here. Consequently that one-summand theorem remains the sharply typed
external interface rather than being disguised as global or integral
nilpotence.

The older `RootStringFiltrationData` route remains a valid independent
linear-algebra theorem, but it is no longer the boundary of the new
source-facing constructor.

## Remaining source boundary

Still open are construction from the group scheme of the integral Chevalley
root spaces and their root vectors; production of the stated generic
root-`sl₂` decomposition and action identification in the concrete source
setting; root subgroup representability and closed immersion; torus recovery;
semisimple generation; smooth reductivity; and schematic-closure equality.
Neither Proposition 4.3.10(b) nor Claim 5.9.5 is claimed complete.

## Archive-29 repair audit (2026-07-31)

The one-summand interface now explicitly requires `[FiniteDimensional K W]`,
and `RootSl2DecompositionData.finiteDimensional` supplies that instance for
each summand.  `raising_pow_eq_zero` is proved by induction on powers through
the intertwining equivalence and coordinatewise application of the external
classification theorem.  There is no caller-supplied global nilpotence.

The descent constructor has been re-audited in Lean.  Its chain is exactly:

```text
summand dimension bounds + one-summand classification
→ global Ω-nilpotence
→ faithfully-flat descent Ω/K
→ torsion-free fraction-field descent K/R
→ RootVectorNilpotenceData
→ rootOneParameter additive law.
```

A field extension is faithfully flat through Mathlib's field-algebra instance.
The intermediate module is `TensorProduct R K M`, and its second extension is
`TensorProduct K Ω (TensorProduct R K M)`.  `action_eq` identifies the twice
base-changed integral endomorphism with the raising action.  The rewrite
`rw [action_eq, ← hpD]` uses `hpD : D.p = p` to change the desired `p`th power
to the decomposition's `D.p`th power.  Neither global nor integral nilpotence
is an input.

## Matrix closed-family continuation

`Conditional/RootSl2ClosedOneParameter.lean` converts the derived integral equality `X ^ p = 0` to the caller's based matrix via `LinearMap.toMatrixAlgEquiv`. The caller supplies only a finite basis and `RootCoordinateData`; no global or integral nilpotence hypothesis is added.
