# Rebuilt actual curve-stalk and proper-target extension milestone

For an integral scheme X smooth of relative dimension one over an arbitrary
field K, `valuationRing_stalk_of_smoothCurve` PRODUCES ValuationRing at EVERY
original stalk. The standard-smooth affine chart, field base-open, localization,
normality and dimension inputs are derived. No supplied valuation/DVR, rational
point, or residue-separability assumption remains.

`exists_global_over_base_of_smoothCurve_to_proper` consequently extends a
given compatible generic morphism into any proper K-scheme Y to an actual
g:X→Y. It proves BOTH g≫sY=sX and equality with the SAME supplied generic
morphism. Every stalk lift is constructed via properness. Generic dominance
and separatedness establish the original base equation.

This does not yet choose a concrete P1 coordinate, prove nonconstancy/finiteness,
or construct the original trace/residue comparison. Those remain separate.

Also included: exact free-open section Hom restriction/postcomposition
naturality, the checked prerequisite for native Mayer–Vietoris class comparison.

Four final fixed-cap checks passed (curve stalk12.84s, generic ext7.47s,
proper extension with base17.09s, free-open naturality6.47s). All exported
axiom reports contain only propext, Classical.choice, Quot.sound. Newly rebuilt,
not recovered from lost415; no repository-wide check or CI claim.
