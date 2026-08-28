import RequestProject.Verified.BoundedAdditiveMatrixFamily

/-!
# Public polynomial-representation cone for bounded AE.3 root families

This entry point exports the verified degree-`<p` universal additive matrix
family and the complete coefficient chain: separated-variable product
extraction, binomial convolution, above-bound product vanishing, coefficient
recursion, derived differential `p`-nilpotence, and identification with the
existing `rootMatrixExp`.

It also exports evaluation at every parameter of every commutative extension
algebra, naturality under algebra homomorphisms, scalar extension of bounded
families, and equality of the resulting actual natural `GL_n` family with
`rootMatrixOneParameter_natural`.  Thus a universal additive polynomial family
of degree `<p`, with identity and differential, is the canonical root-matrix
natural family over every extension algebra and every parameter.

The remaining source-facing work is to construct this bounded polynomial
family from Vasiu's actual represented Chevalley root subgroup and its
root-string coordinate-polynomial formulas.  The later SGA 3 generation step
is not part of this entry point.
-/
