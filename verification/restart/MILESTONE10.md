# Rebuilt milestone 10: global supplied-parameter map and produced MV overlap

New reconstruction, not recovery of the lost package.

`SmoothCurveProjectiveParameter.exists_projectiveParameter_of_smoothCurve` constructs a global map from an integral smooth relative-dimension-one curve over any field to the actual proper projective-line model. Its base equation is proved and its generic map is exactly the constructed `[1:t]` for the supplied function-field element t. The field algebra action is derived from the ORIGINAL structure map on the generic stalk. No all-stalk lift or replacement map is supplied. Finiteness and nonconstancy are not yet claimed.

`MayerVietorisLocalLiftExistence` derives the actual first-minus-second overlap representative from local lifts of the same section using the native kernel universal property, and proves its exact native connecting-class identity. No affine acyclicity, section-surjectivity or representative-comparison assumption.

Both final named modules passed focused fixed-cap checks. Printed axioms: propext, Classical.choice, Quot.sound. Individual exact receipts/logs accompany this note. No broad build/CI claim.

Next gates: establish finite fibres for the nonzero nonunit original parameter, and attach this derived native MV representative to the original module connecting class through the already checked exact-forget naturality. No trace/residue/full Vasiu completion asserted.
