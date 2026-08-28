# Bounded additive coefficient API audit

The verified route uses the nested-polynomial homomorphism
`MvPolynomial (Fin 2) R →+* Polynomial (Polynomial R)`, sending variable zero
to `C X` and variable one to `X`.  Thus
`nestedCoeff a b q := (q.coeff b).coeff a` extracts the inner `S` and outer
`T` exponents without direct `MvPolynomial.coeff` manipulation.

The file `RequestProject/Verified/BoundedAdditiveMatrixFamily.lean` now proves:

- the mapped-variable entry and coefficient formulas;
- `nestedCoeff_outerConstant_mul` and its constant-coefficient specialization;
- `matrixNestedCoeff_bivariateAt_mul`;
- the exact binomial convolution below degree `p`;
- coefficient-product vanishing at total degree at least `p`;
- units of positive natural casts below `p` from factorial units;
- coefficient recursion and the inverse-factorial power formula;
- derived `X ^ p = 0`;
- equality with `rootMatrixExp`, including scalar extension;
- uniqueness of the bounded family and equality of its universal and bivariate
  polynomial presentations.

The universal bivariate identity is never weakened to pointwise equality.  The
degree-`<p` hypothesis is load-bearing: it excludes Frobenius terms.

## Extension-algebra completion (2026-08-02)
The coefficient theorem is stable under arbitrary scalar extension, and
`evalOver` identifies the bounded family with `rootMatrixExp` at every
extension-algebra parameter.  Naturality and natural-family uniqueness are
verified.  No coefficient-extraction or bounded-uniqueness gap remains.
