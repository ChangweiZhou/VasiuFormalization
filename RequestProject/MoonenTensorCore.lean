import RequestProject.Conditional.DerivedAdmissibleTensorInvariance
import RequestProject.Verified.RootStringNilpotence
import RequestProject.Conditional.RootSl2ToTruncatedExponential
import RequestProject.Conditional.RootOneParameterBaseChange
import RequestProject.Verified.EndomorphismNilpotenceDescent
import RequestProject.Conditional.RootSl2DimensionBoundToTruncatedExponential

/-!
# Moonen-facing tensor and root-string core

This is the independent public entry point for the current analysis of Vasiu
Proposition 4.3.10(b) (Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex`).  It exports:

* the preferred forward invariance theorem for the projector, Killing, and
  inverse-Killing degree-four tensors, conditional on
  `EndLieTraceKillingData`;
* the ring-general theorem deriving `X ^ p = 0` from a bounded exhaustive
  root-string filtration;
* the constructor and laws for the resulting integral truncated exponential;
* its verified compatibility with arbitrary commutative scalar extensions;
* generic-fibre root-`sl₂` nilpotence from an explicit bounded irreducible
  decomposition, relative to the precise missing one-summand classification
  theorem, followed by faithful descent to a torsion-free integral lattice.

This module does **not** prove reverse stabilizer recovery, representability by
`G_a`, existence of a root subgroup scheme, smoothness, reductivity, schematic
closure equality, or Proposition 4.3.10(b).  Constructing the integral
Chevalley root vector from the group scheme and producing the concrete generic
irreducible decomposition remain open; Mathlib's missing irreducible `sl₂`
classification theorem is exposed explicitly rather than replaced by a
nilpotence assumption.
-/
