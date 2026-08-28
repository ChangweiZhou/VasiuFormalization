import RequestProject.Conditional.PolynomiallyRepresentedRootFamily

/-!
# Public polynomially represented root-family cone

This entry point exports the verified adapter from an actual natural additive
`GL_n` family with coordinate polynomials of degree `< p` and prescribed
linear coefficient to the canonical truncated-exponential natural family over
every commutative extension algebra and every parameter.

The bounded coefficient family, its reconstruction, universal bivariate
additive identity, identity coefficient, and differential are all derived.
They are not fields of the source-facing representation data.

The exact remaining Chevalley input is representation-theoretic: Vasiu's
actual normalized Chevalley root family must supply its integral root-string
coordinate-polynomial formulas, the resulting maximal root-string degree
bound `< p`, and the linear root-vector coefficient.  Equality with the
truncated exponential is then provided by this entry point.
-/
