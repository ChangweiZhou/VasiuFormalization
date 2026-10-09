# The actual smoothness-defect criterion

For a scheme locally of finite type over a DVR and a point valued in another DVR whose generic image is smooth, the length of torsion in the pulled-back relative differential module is zero exactly when the closed-point image is smooth. This is the actual geometric defect used by Neron smoothening; no smoothness of the closed image or substitute defect predicate is assumed.

The proof reuses the pinned Apache-licensed Anthropic source. Its algebraic core constructs a Jacobian presentation and proves smoothness at a specialization from generic smoothness and equality of cotangent ranks. Local normality of etale and smooth algebras supplies the kernel argument. The scheme consumer then compares generic and residue cotangent ranks through the original stalk maps.

## Place in the original construction

The preceding checkpoint constructs a finite family of flat affine finite-type models catching all index-one valuation points of the original generic elliptic curve. This criterion supplies the stopping condition for smoothening those models.

It does not yet construct smoothening. Uniform bounds on the defect, defect-reducing modifications, gluing and the Neron group model remain. Properness of the resulting model, extension of the original marking and normalized parameters, henselian descent, codimension-one extension, and the full healthy-regular contract also remain. The finite-level extension-property counterexample is preserved.

## Verification

Five new source modules passed ordinary bounded Lean 4.28 compilation. Exact source hashes and successful logs are included; the pinned source mapping and compatibility changes are recorded in the accompanying provenance files. No accepted producer or separate audit was rerun.
