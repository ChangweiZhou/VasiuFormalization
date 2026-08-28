# Chevalley root-string polynomial source audit

## Scope and exact fourth-step target

This audit concerns the corrected fourth step of AE.3 in Vasiu, *Points of the
Integral Canonical Models...*.  The source sentence targeted by this cone, as
transcribed in the task materials, is:

> “If `p ≥ s(H′,M)`, then the normalized root `G_a` subgroups can be recovered
> by exponential maps.”

The longer dependency chain in that step is: recover a common maximal torus,
use the common Lie algebra to identify the integral root operators, recover all
normalized root homomorphisms by their exponentials, and then invoke the SGA 3
big-cell theorem.  This file audits only the root-string-to-exponential part.
The corrected *Points...* source itself is not included as a standalone file in
this repository, so the sentence above is identified explicitly as the supplied
transcription rather than as a new independent edition or page transcription.

## The invariant `s(H′,M)`

In the supplied AE.3 statement, `s(H′,M)` is the maximal dimension of an
indecomposable module occurring when the representation `M` is restricted to a
standard semisimple subgroup whose adjoint group is `PSL₂`.  Along a chosen
root, each such module decomposes into a based raising-operator string.  A
string of dimension `d` has positions `0,…,d-1`; consequently a matrix
coordinate in the root parameter can involve only powers through `t^(d-1)`.
Thus

```text
d ≤ s(H′,M) ≤ p  ⇒  degree ≤ d-1 < p.
```

The Lean structure uses `length σ + 1` for `d`, so the same arithmetic appears
without truncated natural subtraction: `length σ + 1 ≤ s ≤ p` implies
`length σ < p`.  Polynomial degree lives in `WithBot ℕ`, and the proof also
covers zero coordinates.

## Exact standard representation-theoretic formula

Fix an integral basis `e_(σ,r)` for each root string `σ`, with
`0 ≤ r < d_σ`.  The required standard Chevalley input is the following formula
for the **actual** normalized root homomorphism `x_α` in every commutative
extension algebra `A` and at every parameter `t : A`:

```text
(x_α(t))_(σ,q),(τ,r)
  = 0                                      if σ ≠ τ,
  = Σ_{0 ≤ k < d_σ, q = r+k}
      algebraMap(c_(σ,r,k)) * t^k          if σ = τ.
```

Here `c_(σ,r,0)=1`, `c_(σ,r,1)=a_(σ,r)` is the coefficient in

```text
X_α e_(σ,r) = a_(σ,r) e_(σ,r+1),
```

and `c_(σ,r,k)=0` when `r+k ≥ d_σ`.  Equivalently these are the integral
(divided-power) coefficients of the root-string action.  The root operator
kills the terminal basis vector.  This is substantially more precise than the
phrase “Chevalley theory gives the formula”: it specifies the entries,
coefficients, extension-algebra naturality, support, constant term, and linear
term consumed by the adapter.

## Internalized conclusions

`RequestProject/Conditional/IntegralChevalleyRootStrings.lean` internalizes:

* the finite based direct sum of explicitly indexed strings and its bijection
  with the representation basis;
* construction of the coordinate-polynomial matrix from the displayed finite
  sums;
* representation of the actual natural family over every extension algebra;
* the degree-`<p` result from the dimension bound;
* identification of the linear coefficient matrix with `X_α`;
* construction of `PolynomiallyRepresentedRootFamily` and
  `BoundedPolynomialRootFamilyData` (neither is source input);
* equality of the actual family with the canonical truncated exponential;
* construction of a primitive coordinate from a terminal adjacent pair whose
  raising coefficient is a unit;
* coordinate-ring surjectivity and closed immersion relative only to the
  existing affine and determinant-open interfaces.

## Exact standard interfaces left as input

The formal source interface is
`ChevalleyRootHomomorphismFormulaData`.  It asks standard integral Chevalley
representation theory to provide the displayed divided-power formula for the
actual normalized root family.  It does not ask for coordinate polynomials,
degree bounds, bounded data, or exponential equality.

The primitive-coordinate construction additionally asks for one nontrivial
string whose terminal raising coefficient is a unit in the intended base.
This unit condition is stated explicitly because arbitrary integral
root-string coefficients need not all be units after arbitrary base change.
Construction of these formula data and verification of this unit adjacent
coefficient for every representation appearing in Vasiu remain
source-specific representation-theoretic work.  Thus coefficient extraction,
bounded uniqueness, and the Chevalley formula adapter are complete; actual
source instantiation, mixed-range multi-root descent, and SGA 3 assembly remain.

## Two-group application (2026-08-02)
`AE3NormalizedRootRecovery` applies this adapter separately to both represented
overlap groups and proves their actual normalized root families equal from the
common integral root matrix, over every extension algebra and parameter.

## Timeout rescue status clarification (2026-08-02)
The two-group normalized-root application remains verified exactly at the
natural-family and represented root subgroup functor level, conditional on the
supplied integral formula data and common root matrices.  No group equality is
inferred.  Mixed-range labelled decomposition/descent and SGA 3 big-cell group
extensionality remain external inputs.
