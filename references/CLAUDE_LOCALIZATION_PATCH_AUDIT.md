# Claude localization patch audit

## Trusted baseline

The trusted Aristotle tree was built before porting the candidate changes. `lake build`
completed successfully (8095 jobs), but the source scan exposed the known executable
`sorry` in `SourceDerivedHorizontalLocalization.lean` and the pre-existing
`all_goals try exact?` in `HenselianFactorTransitivity.lean`.

## Candidate scope and trust

The candidate archive differed from the baseline in exactly these Lean files:

- `RequestProject/Conditional/SourceDerivedHorizontalLocalization.lean`
- `RequestProject/Verified/QuadraticHorizontalParity.lean`
- `RequestProject/Conditional/ActualCompletedLocalTheorem.lean`

The archive was explicitly reported as not built. It was inspected as a patch rather
than copied wholesale.

## Rejected statement and accepted correction

The original field universally concluded
`Algebra.Etale (Localization.AtPrime p) (Localization.AtPrime P)`. This is false in
full generality because Mathlib's `Algebra.Etale` includes finite presentation, while
a prime localization of the target need not be finitely presented over the source
local ring. The corrected package concludes only
`Algebra.FormallyUnramified ... ∧ Algebra.EssFiniteType ...`, exactly what the reduced
special-fibre argument requires.

For the report's illustrative infinite-prime-family counterexample, the field must be
infinite; one may explicitly take `k = ℚ`. No counterexample was formalized.

## Candidate defects found and repaired

The candidate replaced three already checked terms in
`adjustedRoot_mem_atPrimeFractionRing` by three `exact?` placeholders. The baseline
proof was retained verbatim at these points:

- `exact normal_horizontalLocalization P`
- `exact Algebra.algebra_ext OreLocalization.numeratorRingHom.toAlgebra ...`
- `exact Eq.congr_right rfl`

The candidate localization proof initially failed because explicit `Algebra R Es` and
`Algebra R EP` declarations selected scalar actions incompatible with the localization
scalar actions expected by `IsScalarTower`. Removing those duplicate algebra structures
allowed the canonical structures to agree. Two `EssFiniteType.of_isLocalization` calls
also omitted the explicit target argument and were parsed with a submonoid where a ring
was expected; supplying `Localization.Away s` and `Localization.AtPrime P` repaired them.
