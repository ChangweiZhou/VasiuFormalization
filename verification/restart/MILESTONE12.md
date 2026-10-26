# Rebuilt milestone 12: actual finite map for the ORIGINAL stalk parameter

`VasiuICM.RationalExtension.exists_finite_projectiveParameter_of_stalk_parameter` now proves:

For any field K, integral X with original structure map sX smooth of relative dimension one and proper, any original point x and supplied t in its ORIGINAL stalk with t nonzero and nonunit, there exists g:X→P1_K which is finite, lies over the SAME K-base, and whose generic restriction is exactly `[1: algebraMap(stalk_x,functionField)(t)]`.

No valuation, scalar-compatibility, transcendence, generic-map, fibre-bound or finiteness premise remains. Both K actions are derived from the original structure map by Spec.preimage. The stalk map is the native stalkSpecializes/function-field map. Transcendence follows from nonzero/nonunit and native integral-over-field unit theorem, with no residue separability assumption. Every original stalk valuation is produced by checked smooth-curve geometry; proper extension retains the SAME generic map. Noetherianity/closed-point/finite-fibre inputs to native proper-plus-quasi-finite finiteness are derived.

Named supporting modules in this packet: ProperCurveFiniteMap, ProjectiveLineTranscendentalPoint, FiniteProjectiveParameter, StalkParameterScalarCompatibility, FiniteStalkProjectiveParameter. Each passed focused Lean 4.28 fixed-cap checks; exact receipts/logs included. Printed axioms only propext, Classical.choice, Quot.sound. No repository-wide build or CI claim.

Scope remaining: prove surjectivity and exact identity-origin/neighborhood parameter equation for later trace construction; attach to original Abelian data without supplied extra geometry. This is not yet a finite-flat/trace/residue/Vasiu completion. Newly rebuilt, not recovery of lost sources.
