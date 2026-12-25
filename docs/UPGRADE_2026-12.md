# Toolchain upgrade, December 2026

Lean/Mathlib `v4.28.0` → Mathlib `v4.31.0` → `v4.34.0` → `6b934b0` (2026-12-02, Lean `v4.37.0-rc1`), then AxiomMath/Stacks `0fda226`. Each step ended with a full build of every module except the 68 in `docs/HISTORICAL_CALLERS_EXCLUDED.md`. Intermediate states are on branches `checkpoint/baseline-v4.28`, `hop/v4.34-wip` and `hop/v4.37-wip`; the 2,926 old verification snapshots are on `archive/verification-snapshots-20261222`.

Kinds of change: missing imports; renamed or re-stated Mathlib lemmas; removal of about 300 local backports that Mathlib or Stacks now has; `Sheaf.val` → `.obj`; `Aut` as a structure (`Aut.ext`, `.asIso`); `Polynomial` as `AddMonoidAlgebra R ℕ`; local `maxHeartbeats` raises with comments; a few proofs restated so that two forms of the same family meet syntactically (kernel timeouts). No `sorry`, `admit`, new `axiom` or `native_decide` was added.


Declarations whose original signature text has no identical counterpart (ignoring whitespace, parentheses, `noncomputable` and Aut `.asIso`): 720.

## Removed declarations (305)

All are in compatibility/backport files (External/FLT `*Compat*`, Reuse/Mathlib*, Reuse/Anthropic*, Vasiu/Donor*) or three helper lemmas whose names Mathlib now declares. 258 of the 269 distinct names are declared by Mathlib or Stacks at the new revisions; the other 11 (anthropic_isPullback_iterated, flatTensorCotangentSpace_tmul, flatTensorCotangentSpace_tmul_tmul, h1CotangentMapCompApply, ofAbs, ofVal, smul_restrictAppIso_hom_apply, toAbs, valuedAdicCompletion_def, valued_ofCompletion, valued_toCompletion) were helper API with no remaining use; every file that used them builds.

## Reworded signatures

Mechanical, same meaning: named arguments `(R := R)` added; sheaf `.val` → `.obj`/`.hom`; structure coefficient access `.coeff` (MonoidAlgebra/AddMonoidAlgebra/LaurentPolynomial are structures now); type ascriptions `(… : A →+* B)`; `K.normalizer` → `Subgroup.normalizer (K : Set Γ)`; `Polynomial.commRing` → `AddMonoidAlgebra.commRing`; Mathlib renames (`ramificationIdx (algebraMap A B)` → `ramificationIdx'`, `IsGoodReduction` → `HasGoodReduction`, `restrictUnitIso` → `restrictUnitIsoPullback`, `P.of_isIso` → `P.ofIsIso`, `U.toOpens` → `U.1`, `Finset.antidiagonal.*` → `Finset.HasAntidiagonal.antidiagonal.*`); Aut `.hom` → `.asIso.hom`.

Needing a closer look, checked by hand:
- `Submodule.IsLattice` → `Submodule.IsFullLattice` (3 statements, StandardModularFullLevelLattice): Mathlib split the old notion; the new `IsFullLattice` is the old `IsLattice` (finitely generated, spanning) plus a linear-independence condition, so the statements are at least as strong.
- ProjectiveIdealCohomologyCompletionComparison/Equiv: codomain written as the reducible `completedComplexHomology R a C q := C.homology q`; same object.
- `instance horizontalPrimeIdeal_isPrime` became a `theorem` (same statement; no longer an instance).
- `GL2TimesGmSplitReductive.sum_smul_counit`: index type generalized (stronger).
- `Vasiu/TargetMSourceFaithful.lean`: unchanged.

No statement was found to be weakened. Full lists: phase6/gone437.json (on the cloud machine).

## Scalar actions in `≃ₐ` statements (the Dec 2 `AlgEquiv` takes bare `SMul`)

A Lean check (phase6/smulchk on the cloud machine) walked the elaborated type of every declaration
with an `AlgEquiv` in the 51 files that use `letI … toAlgebra` and `≃ₐ`, and recorded every scalar
action that is not `Algebra.toSMul`. 20 files had such actions; in 9 declarations the statement
itself has a `letI` algebra. In each of the 9 the flagged action is on the other side of the
equivalence from the `letI` algebra and is Mathlib's standard one for that type (`Pi.instSMul` on a
product of the `letI` factor algebras, `instSMulOfMul` for `A` over itself, `Submodule.smul`,
`TensorProduct.leftHasSMul` on `S ⊗ L` over `S`), or the explicit shortcut
`originKernelExplicitSMul := Algebra.toSMul` added in the Dec 2 step. No statement changed its
scalar action.
