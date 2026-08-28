## Bounded-family polynomial stage (verified)

`RequestProject.Verified.BoundedAdditiveMatrixFamily` verifies the complete
source-relevant degree-`<p` uniqueness argument.  Starting from the actual
universal identity `F(S+T)=F(S)F(T)` in the bivariate polynomial matrix ring,
it derives the exact binomial coefficient convolution, above-bound product
vanishing, inverse-factorial coefficient recursion, differential
`p`-nilpotence, equality with `rootMatrixExp`, scalar-extension compatibility,
and uniqueness.  The proof uses nested ordinary polynomials; it does not
replace the universal identity by pointwise equality.  The degree bound
excludes Frobenius terms.

## Remaining source-facing boundary

Still open are:

- constructing the bounded polynomial family attached to Vasiu's actual
  represented normalized Chevalley root subgroup;
- supplying its integral root-string basis and proving the numerical degree
  bound coming from `p ≥ s(H',M)` case by case;
- distinguishing and completing the `p > 2s` and `s ≤ p ≤ 2s` source cases;
- identifying both groups' normalized root families through bounded-degree
  uniqueness;
- applying the exact SGA 3 big-cell/generation theorem to recover equality of
  reductive overlap groups.

No case-specific numerical bound and no SGA 3 group-equality conclusion is
claimed here.  Assertions requiring the corrected *Points...* argument rather
than the original Va2 proof remain source inputs to the next round.

## Full extension-parameter upgrade (2026-08-02)
The bounded universal additive-family cone now identifies evaluation at every
`t : A` for every commutative `R`-algebra `A`, not merely parameters in the
image of `R`.  Its packaged natural `GL_n` family equals the canonical root
matrix family pointwise.  The remaining AE.3 input is construction of the
actual represented Chevalley coordinate-polynomial family and, later, the
SGA 3 generation theorem.

## Polynomial representation adapter boundary (2026-08-02)
An actual natural additive matrix family represented by degree-`<p` coordinate
polynomials is now proved equal to the canonical truncated-exponential natural
family.  The exact remaining AE.3 representation-theoretic input is that the
actual normalized Chevalley root family has the standard integral root-string
coordinate polynomials, maximal root-string degree `<p`, and linear
coefficient equal to the integral root vector.  SGA 3 big-cell generation and
reductive-overlap equality are not begun here.

## Integral Chevalley root-string adapter update (2026-08-02)
The previous generic polynomial boundary is now connected to an actual
normalized root family by `IntegralChevalleyRootStrings`.  Its sole standard
representation-theoretic family input is the explicit divided-power entry
formula recorded in `CHEVALLEY_ROOT_STRING_POLYNOMIAL_SOURCE_AUDIT.md`;
coordinate polynomials, degree `<p`, the root-vector linear coefficient,
bounded data, and exponential equality are derived.  A primitive coordinate
is derived from an explicitly unit terminal adjacent coefficient.  Constructing
these data uniformly for Vasiu's representations, two-group root-family
equality, and SGA 3 generation remain open.  The numerical cone now verifies
easy-range arithmetic and rank-one mixed-range `E/F` string-position recovery;
multi-root mixed-range assembly is isolated as the exact indexed signature
descent theorem.

## Two-group normalized-root update (2026-08-02)
For supplied actual Chevalley formula data and common integral Lie root matrices,
the project now proves equality of every positive and negative normalized
natural family and its explicit represented root subgroup functor.  The only
remaining fourth-step standard input is the exact indexed SGA 3 big-cell theorem.

## Timeout rescue correction (2026-08-02)
Normalized root natural-family equality and represented root subgroup functor
equality remain verified, conditional on supplied integral Chevalley formulas
and common root matrices.  This does not imply equality of reductive groups.
The prior SGA 3 wrapper was reflexive at its decisive premise and is
quarantined.  The actual common-ambient, same-image, schematically-dense
big-cell theorem still needed is stated in `SGA3_BIG_CELL_EXACT_BOUNDARY.md`.
