import RequestProject.Conditional.SourceDerivedCompletedLocalTheorem
import RequestProject.Conditional.GSTFiniteLevelFromWittDensity
import RequestProject.Conditional.DerivedAdmissibleTensorInvariance
import RequestProject.Conditional.RootVectorTruncatedExponential

/-!
# Minimal verification core

This is the single small public entry point for three separate algebraic kernels
used in the source program.  It deliberately does not import
`RequestProject.Main`.

## Completed local and finite-level going-up

* `VasiuICM.Conditional.sectioned_finite_twoGroup_completedCover_isEtale_actual`
  is the completed-local result.  Its proof derives the relative adjacent
  alternatives, faithfulness, étaleness away from the uniformizer, first bad
  stage, horizontal parity, and sectioned quadratic contradiction from the
  supplied completed tower and named standard algebra packages.
* `VasiuICM.Conditional.gst_preabelian_finiteLevel_sourceDerived` is the
  source-derived finite-level corollary.  It remains conditional on canonical
  Witt-lift geometry, the source-specific density input, generic étaleness, and
  purity; it is not an unconditional finite-level theorem.

## Forward degree-four tensor invariance

`targetLie_le_degreeFourTensorStabilizer_of_perfectForms` is the
preferred minimal statement.  Its visible input
`EndLieTraceKillingData R M` supplies finite freeness and perfect
restricted trace and actual Killing forms.  The conclusion is only the forward
inclusion of the target Lie algebra in the infinitesimal stabilizer of the
projector, Killing, and inverse-Killing degree-four tensors.

## Truncated exponential

`VasiuICM.truncatedExp_smul_mul_truncatedExp_smul` is the ring-general algebraic
law.  The source-facing endomorphism-valued function
`VasiuICM.RootVectorNilpotenceData.rootOneParameter` has identity, additive,
unit, and inverse laws given by `rootOneParameter_zero`,
`rootOneParameter_add`, `rootOneParameter_isUnit`, and
`rootOneParameter_inverse`.  This function is not a root subgroup scheme or a
morphism of affine group schemes.

These three kernels are intentionally not combined into a conjunction theorem.
They do not prove Proposition `prop:lie-recovery` or the global program.
-/
