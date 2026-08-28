# AE.3 P2 quotient amalgam and descent progress

Date: 2026-08-15

## Scope and correction

This report records a narrow P2 advance on the represented corrected-AE.3
path.  It does **not** complete P2 or prove reductivity.

The historical `AE3RepresentedAmalgamPilot` places every local group over one
common base ring.  It therefore cannot receive the constructed component
groups of `PC` §4.3.6(3): chart `i` is over `R / I_i`, while the overlap of
charts `i,j` is over `R / (I_i + I_j)`.  Its equalizer and tensor-lift results
remain valid for diagrams that genuinely have a common base, but are not the
carrier for the actual quotient-indexed component groups.

`RequestProject/Conditional/AE3RepresentedQuotientAmalgam.lean` is the honest
replacement carrier.  It does not claim affine-group effectivity.

## Constructed quotient-indexed diagram

`AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram` contains
only the two chart indices, their exhaustiveness, and actual
`FullBigCellEvidence`.  From the previously constructed component closures it
derives:

- `leftGroup` over `R / I_left`, `rightGroup` over `R / I_right`, and
  `overlapGroup` over `R / (I_left + I_right)`;
- `restrictLeft` and `restrictRight`, with scalar compatibility proved by
  `quotientRestrictLeft_scalar` and `quotientRestrictRight_scalar`;
- the actual subring `coordinateEqualizer` of compatible coordinate pairs;
- `baseEqualizerEquiv`, identifying `R` with the two-chart scalar equalizer.

The base equivalence is not assumed.  It is obtained from
`TwoIdealQuotientEqualizer.baseEquivCompatible` and
`ComponentIdealFamily.baseEquivTwoComponentEqualizer`; exhaustiveness of the
two component ideals derives their zero intersection.

## Other boundary reductions

`RequestProject/Conditional/AE3FiniteFreeSource.lean` removes a
caller-selected basis from the source interface.  Under actual
`Module.Free R₀ M₀` and `Module.Finite R₀ M₀` instances,
`PiLocalizedAE3Group.FiniteFreeSourceData.toFreeSourceData` installs
`Module.Free.chooseBasis`.  The actual `H0Prime` and projector remain source
data; presentation-independence under change of basis is not claimed.

`RequestProject/Conditional/AE3PiContractedFactorization.lean` proves the
generic-to-integral extension--contraction step.  In particular,
`PiGenericFibreSubgroupData.contractedIdeal_le_ker_of_localized` derives that
an integral map kills the contracted ideal from a compatible localized map,
injectivity of the target localization, and annihilation of the generic
ideal.  `quotientRingHomOfLocalized` and `quotientAlgHomOfLocalized` construct
the resulting actual quotient maps.

The `H0PrimeRootBigCell.Certificate` has also been tightened.  The big-cell
annihilation is no longer a separate field: `rootTorusRootMap_annihilates`
derives it from the actual root and torus factorizations using the Hopf
coideal.  `rootFactors_of_ideal_le_rootSubgroups` turns genuine represented
root-subgroup containment into the root factorization input.
`Certificate.H0Prime_eq_subgroup₂` identifies the actual source subgroup
with the second represented subgroup when the two torus maps agree.  These
are concrete maps and ideal equalities, not a reductivity predicate.

## Tensor-lift progress and exact gap

`RequestProject/Conditional/AE3TensorEqualizerHopfDescent.lean` now separates
tensor descent from the obsolete common-base assumption.

- `TensorTargetDescent` permits an arbitrary target family.  Its
  `effectivity_of_inRange_of_jointlyInjective` shows that existence in the
  range plus joint injectivity is exactly the unique-lift input, and
  `liftAlgHom` constructs the algebra homomorphism once that input is proved.
- `QuotientIndexedTensorDescent` specializes the target on chart `j` to the
  mathematically correct native tensor product
  `B_j ⊗[ R / I_j ] B_j`.  `tensorEvaluation` and
  `localComulOverGlobalBase` construct the comparison maps without pretending
  that the local Hopf algebras share base `R`.

The actual `QuotientIndexedTwoChartDiagram.coordinateEqualizer` has not yet
been proved tensor-effective.  It now has its canonical global `R`-algebra
and actual cross-base evaluations, and
`AE3RepresentedQuotientTensorDescent.lean` instantiates the native tensor
problem on that exact equalizer.  The exact
load-bearing algebraic gap is:

1. prove that each componentwise comultiplication family lies in the range of
   the tensor evaluations; and
2. prove the constructed ordinary chart base-change comparisons bijective by
   the two-ideal/Milnor patching theorem.

The former standalone joint-injectivity boundary has since been removed:
`TwoIdealQuotientEqualizer.flatComponentPair_injective` detects a flat module
on the two quotient components, and
`TensorTargetDescent.tensorEvaluationsJointlyInjective_of_twoIdeal_flat`
applies this to `E ⊗[R] E`.  Thus flatness of `E`, the already proved
intersection equation, and bijectivity of the constructed ordinary chart
comparisons derive uniqueness.  `nativeTensorComparison_injective_of_coordinate_bijective`
derives tensor injectivity through the canonical tensor-square base-change
equivalence.  Both coordinate restrictions to the overlap are now proved
surjective.  `effectivity_of_inRange_of_twoIdeal_flat` packages these results
with the remaining range proof.

After the unique lift, coassociativity requires the corresponding
triple-tensor comparison, and the descended coordinate algebra still needs
finite type.  The old-pilot specialization remains available, but does not
discharge these quotient-indexed obligations.

## Integral source closure and final descent adapter

`RequestProject/Conditional/AE3RepresentedIntegralH0Closure.lean` constructs
the integral ambient `GL_Index/R₀`, the localized ambient comparison, the
transported actual `H0Prime` ideal, and its schematic contraction.  Given
actual coideal descent, `closedSubgroup` is the represented integral closure
and `closedSubgroup_genericIdeal_eq` proves its generic fibre is the prescribed
`H0Prime`.  `genericFibreFlat_of_H0PrimeFlat` transports generic flatness;
flatness or smoothness of the actual contracted quotient is still required to
construct `HasHopfClosure`.

`CorrectedAE3Global.representedStrictHenselianDescentBoundary` then fills the
legacy integral ambient, closure, generic comparison, and generic-ideal
identity from that construction.  It deliberately still takes the two later
theorems: `globalComparison` with the constructed group over `R`, and
faithfully-flat/strict-henselian reductivity descent.  Thus this is an honest
adapter to the remaining standard boundary, not a proof of reductivity.

## Remaining P2 gate

P2 remains open.  In addition to the tensor range/joint-injectivity,
triple-tensor, and finite-type obligations above, the project must still:

1. construct root/torus/big-cell certificates and contracted-quotient
   smoothness or flatness for the actual corrected branches;
2. construct the quotient-indexed global affine-group effectivity theorem;
3. prove componentwise closed embedding and compare the integral `R₀`
   closure after base change with the global group over `R`;
4. supply the standard reductivity and strict-henselian descent theorems; and
5. complete overlaps beyond the two-chart slice and source-wide migration.

No declaration in this milestone is an `IsReductiveClosure` predicate, and no
new reductivity conclusion is claimed.

## Verification scope

Implementation agents reported focused Lean checks for the stabilized modules.
This documentation lane ran no Lean test or build; it performed only a
documentation diff check.
