# Finite flat intrinsic three-torsion

The actual kernel of multiplication by three on the constructed projective commutative group scheme is finite and flat over its coefficient base. `intrinsicThreeTorsionFiniteFreeSpecIso` presents it as the spectrum of the actual algebra `A × AffineDivisionRing a1 a3`, and `intrinsicThreeTorsionFiniteFreeSpecIso_over` proves compatibility with the base projection.

The affine division quotient is identified as an A-algebra with a monic quartic/quadratic tower. `affineDivisionBasisEight` constructs its eight-element basis. `threeDivisionTotalBasis` constructs the nine-element basis of the total algebra. These bases exist over every commutative ring with 3 invertible, including the zero ring and nonreduced rings; the numerical finrank statements assume a nontrivial base.

The scheme consequence additionally uses ellipticity of the sparse curve with coefficients `(a1,0,a3,0,0)` and invertibility of `a3^3*(a1^3-27*a3)`. The existing scheme-theoretic zero-fibre decomposition and the checked intrinsic-tripling comparison give the actual presentation. Theorems `intrinsicThreeTorsion_finite` and `intrinsicThreeTorsion_flat` concern the genuine kernel structure map.

All three new producers compiled under Lean 4.28.0. The algebra producer passed in session90819; the final geometric and intrinsic transports passed in session94693. No additional old-result audit was run. Sources and actual compiler logs are retained under `verification/intrinsic-three-torsion-finite-flat-20261009/`.

Next is the rational level-three presentation with its actual group-law compatibility, reusing the existing verified section-addition table. Full intrinsic level moduli/towers and healthy-regular extension are still unfinished.
