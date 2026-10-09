# A genuine basis splits the intrinsic étale kernel

A genuine intrinsic Drinfeld basis now constructs an isomorphism from the coproduct of n² copies of its test scheme to the literal base-changed n-torsion kernel. The map is over that test scheme and each component is exactly the specified linear combination of the original basis sections. Over an affine test algebra A, the kernel is explicitly isomorphic to Spec(A^(n²)), preserving all evaluation sections. The finite-product comparison also handles a base ring in an arbitrary universe.

The hypotheses are the original separated commutative group scheme, smooth of relative dimension one, an étale intrinsic n-torsion kernel, and the actual divisor-basis equality. No splitting, disjointness, or global rank formula is assumed. The proof derives disjoint graph images from the étale Cartier graph product, proves coverage, and identifies the resulting subscheme with the literal intrinsic kernel pullback. A basis also forces rank n² at every point beneath its test scheme.

The checkpoint additionally proves that genuine basis generators are n-torsion, identifies the indexed combinations with the existing represented section group, and proves their multiplication and scaling formulas. For m dividing n, explicit residue arithmetic identifies the indices annihilated by m with the n/m-scaled lower-level indices. The canonical inclusion of the actual lower torsion kernel into the upper one is constructed and proved closed, and open when both kernels are étale.

## Checked scope

Eight new producer modules passed the ordinary Lean 4.28.0 checks, with exact source hashes and logs under verification/intrinsic-basis-splitting-20261009. Accepted group laws, finite étale torsion, and fixed-level representability were reused. The graph cover construction retains the licensed Anthropic attribution to commit 6e837e75355538c7f80bab5b956861e86c4eacc2; the new Cartier disjointness and actual-kernel adapters close its geometric premise.

This does not yet claim the varying-level divisor-basis preservation theorem, a completed full-level tower, flatness or étaleness of the representing algebra, global rank n² without a basis, pairings, nonunit torsion, or healthy-regular extension. The immediate next step is the exact lower-kernel component and ideal calculation needed for level forgetting.
