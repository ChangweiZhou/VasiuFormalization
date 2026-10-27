# Rebuilt milestone 94 — targeted original boundary lifting

For an actual module short exact sequence and a specified original section, zero of its boundary's abelian H1 image now produces an actual original module-section lift. This uses exact-forget boundary naturality and native H0/Ext exactness for that section only. It does NOT assume or assert injectivity of the entire module-Ext forgetful map.

The actual original identity principal-parts corollary gives a global identity-divisor section lifting the specified principal part, and hence zero of the original derived obstruction, from its specified abelian image zero.

Also checked: first-minus-second lifting from the generic all-functional scalar representation, via the genuine range-sum dual separation. Representation remains an explicit intermediate premise here, already produced by the actual geometry in M93.

Focused checks: ModuleConnectingImageZeroLiftV2 22.41s; IdentityPrincipalPartsImageZeroLiftV1 23.06s; ResidueKernelDifferenceLiftV2 4.09s. Standard axioms only; fixed Lean4.28 caps unchanged. Named checks are actual import prerequisites only; no global audit/build or CI pass claim.

Remaining: attach actual restriction maps to residue-zero difference lifting, native MV/H1 detection, and SAMEω inverse-frame transport for the specified original boundary. Then combine with the retained original weighted-residue readback for the ML converse. No final ML or rank claim in this milestone.
