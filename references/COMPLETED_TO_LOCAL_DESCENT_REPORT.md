# Completed-to-local descent report

1. **Faithfully-flat descent.** `Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat` is provided in `Verified/EtaleFaithfullyFlatDescent.lean`. The current upstream proof was audited. The pinned library lacks the upstream cotangent-complex base-change development, so the permitted narrow `FaithfullyFlatEtaleDescentPackage` fallback is used.
2. **Finite presentation.** The pinned library already provides `Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat` in `Mathlib/RingTheory/Finiteness/Descent.lean`.
3. **Formal étaleness.** Upstream descends formal unramifiedness via Kähler differentials and formal smoothness via flat descent plus base change of `H1Cotangent`. The latter base-change file and dependencies are unavailable in the pinned tree; this is exactly the standard ingredient isolated by the narrow package.
4. **Completed comparison.** `CompletedSelectedBranchComparison` contains only `TensorProduct R₀ R E₀ ≃ₐ[R] Ê`.
5. **Local-cover adapter.** `CompletedLocalCoverAdapter` contains only the final comparison to `T.SelectedCompletedStage T.length`.
6. **Actual local theorem.** `sectioned_finite_twoGroup_localCover_isEtale` invokes the completed theorem and then `etale_of_completed_branch_etale`; it duplicates no first-bad-stage, parity, or factor proof.
7. **Remaining geometry.** Concrete construction of `CompletedLocalCoverAdapter.finalComparison`, and a proof/instance of the standard faithfully-flat étale descent package for this pinned dependency set, remain explicit obligations.
8. **Axioms.** The proved adapter theorems add no declarations via `axiom`; the descent package is an explicit theorem parameter rather than a global axiom.
9. **Build.** The full project build succeeds.
10. **Hygiene.** New source contains no `sorry`, `admit`, `unsafe`, or `implemented_by`.
