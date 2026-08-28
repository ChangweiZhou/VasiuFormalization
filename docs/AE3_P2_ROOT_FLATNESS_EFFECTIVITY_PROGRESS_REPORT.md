# AE.3 P2 root, flatness, overlap, and effectivity progress

Date: 2026-08-15

## Scope

This report records a narrow P2 advance along the represented finite-free
corrected-AE.3 path.  It supersedes older statements that source flatness,
reduced-overlap evidence, and affine-group effectivity must all be supplied as
independent conclusions.  It does **not** claim completion of P2, Target O, or
the corrected branches of `PC` §4.

## Actual constructions

### Root/big-cell route to smoothness of `H₀'`

`RequestProject/Conditional/AE3H0PrimeRootBigCellSmoothness.lean` defines the
namespace `H0PrimeRootBigCell`.

- `PrincipalSmoothCover.smooth` proves smoothness from an actual family of
  principal localizations whose defining elements span the unit ideal.
- `factoredBigCellMap` factors the represented SGA 3 big-cell coordinate map
  through the actual quotient coordinate ring of a closed subgroup.
- `Certificate` records concrete root, torus, and big-cell factorization
  through the actual `H0Prime`, a smooth represented torus, principal cover
  elements, their unit-ideal equation, and bijectivity of the induced
  localization maps.  It does not contain a smoothness or flatness field.
- `Certificate.H0Prime_ideal_le_rootSubgroup`, `Certificate.smooth_away`, and
  `Certificate.principalSmoothCover` expose the geometric content.
- `Certificate.H0PrimeSmooth` derives the actual `Algebra.Smooth` statement for
  `O(H₀')`; `Certificate.H0PrimeFlat` then supplies the exact
  `AE3RepresentedPiClosure.H0PrimeFlat` proposition consumed by the represented
  contraction path.

Thus `H0PrimeFlat` is no longer intrinsically a terminal supplier on this
route.  The honest source boundary is construction of `Certificate` from the
corrected branch: normalized integral root data, the represented torus and big
cell, factorization through `H₀'`, and an actual principal-open translate
cover.

### Flatness of the actual contracted quotient

`RequestProject/Conditional/AE3ContractedQuotientFlatness.lean` gives two
concrete criteria for the remaining quotient flatness.

- `PiContractedQuotientFlatness.MaximalLocalizationFree` says that the actual
  contracted quotient becomes free after localization at every maximal ideal
  of its actual base.
- `flat_of_maximalLocalizationFree` proves flatness by the local criterion;
  `maximalLocalizationFree_of_free` gives a genuine non-vacuity witness.
- `flat_of_smooth` derives flatness from actual `Algebra.Smooth`.
- The global and component namespaces provide
  `flatClosureDataOfH0PrimeFlatOfSmooth` and
  `flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree`, together with the
  corresponding `hasHopfClosure...` constructors.  The component path also
  constructs the legacy component package from these criteria.

The root/big-cell module further defines `RootBigCellPrincipalCover` for an
arbitrary actual affine algebra.  Its global and component adapters show that
a root-built principal cover of the actual contracted quotient closes the
flatness/coideal loop without first assuming a closed subgroup structure on
that quotient.

No theorem here proves that the particular global or chartwise contracted
quotients satisfy either criterion.  Constructing their root-built covers, or
proving their smoothness or maximal-localization freeness, remains open.

### Full overlap evidence now determines reduced evidence

`RequestProject/Conditional/AE3RepresentedOverlapRecovery.lean` now proves
`reducedGroups_equal_of_full`: equality of the constructed groups over the
full overlap is preserved by base change to the reduced overlap.  Consequently
`toReducedEqualityDataOfFull` constructs the old reduced-equality package from
`FullBigCellEvidence`.

`RequestProject/Conditional/AE3RepresentedGlobalInput.lean` therefore makes
`toINDTwoComponentData` take only `FullBigCellEvidence`; it constructs both the
reduced package and the legacy thickening-recovery interface.
`representedIND_overlapEquality` is the resulting full overlap equality.  The
represented path no longer asks for a logically duplicate reduced big-cell
comparison.

The remaining boundary is construction of `FullBigCellEvidence` from the
corrected `PC` branches: normalized integral root data, equality of the torus
factors, the represented SGA 3 big-cell theorem, and identification of its two
subgroups with the constructed component pullbacks.

### Effectivity is derived from the actual equalizer

`RequestProject/Conditional/AE3RepresentedEqualizerEffectivity.lean` connects
the represented pilot directly to the public equalizer and global package.

- `localDescentData`, `diagramEqualizerEquiv`, and
  `descendedCoordinateEquiv` are canonical constructions.
- `EqualizerEvaluationCompatibility` requires only the exact counit and
  comultiplication compatibility that makes each canonical chart evaluation a
  bialgebra morphism.
- `equalizerEvaluationBialgHom` constructs the local pullbacks.
- `toAffineGroupDescentEffectivity` constructs the entire
  `AffineGroupDescentEffectivity`: no descended group, coordinate equivalence,
  or family of local pullbacks is independently selected.
- `CorrectedAE3Global.GlobalAmalgamationData.ofRepresentedEqualizer` constructs
  both `localData_of_overlap` and `effectivity_of_overlap` when the diagram is
  actually `AE3RepresentedAmalgamPilot.toDiagram`.

The exact standard descent boundary is still
`AE3RepresentedAmalgamPilot.EqualizerHopfDescent`: a finite-type Hopf structure
on the compatible-family equalizer, compatible with its existing subalgebra
structure, plus preservation of counit and comultiplication by the canonical
evaluations.  Mathematically, the missing hard step is the tensor-equalizer
exactness that makes the componentwise comultiplication land in `E ⊗ E`.

## Remaining P2 gate

P2 is not complete.  The following remain load-bearing:

1. Construct the `H0PrimeRootBigCell.Certificate` from every corrected source
   branch rather than accepting it as branch evidence.
2. Prove smoothness or maximal-localization freeness, or construct root-built
   principal covers, for the actual global and every component contracted
   quotient.
3. Construct `FullBigCellEvidence` from the corrected numerical/root/torus
   branches and represented SGA 3 theorem.
4. Construct the represented amalgamation pilot from the actual component and
   overlap diagram, and prove the equalizer Hopf/tensor exactness boundary.
5. Prove the remaining quotient-cover reductivity, componentwise closed
   embedding, and faithfully-flat/strict-henselian descent theorems.
6. Complete source-wide ambient integration, central quotients, all corrected
   branches, and legacy-consumer migration.

The current milestone removes duplicated suppliers and supplies concrete
routes to the next obligations.  It does not establish reductivity of any new
group or an unconditional global corrected-AE.3 endpoint.

## Verification scope

The implementation agents used focused Lean checks for the new modules.  This
documentation lane ran no Lean build; it performed only documentation
consistency and diff checks.
