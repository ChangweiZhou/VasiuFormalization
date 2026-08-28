import RequestProject.Verified.SeparatedSpectrumProjectors

/-!
# Moonen-facing integral torus-weight kernel

This public entry point exports the unit-separated finite-spectrum theorem used
in the weight-decomposition sentence following Proposition
`prop:lie-recovery`, §3.2 of `Vasiu_integral_models_streamlined.tex`.

The verified kernel constructs integral orthogonal Lagrange projectors, a
complete direct-sum decomposition, and scalar action on each summand from a
split annihilating polynomial and unit-separated weights.  Supplying these
hypotheses from Vasiu's actual integral Cartan operator and bounded root-`sl₂`
weights remains source-specific and is not asserted here.
-/
