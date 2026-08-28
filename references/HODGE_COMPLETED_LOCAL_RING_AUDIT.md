# Hodge completed-local-ring audit

## Source passage

This audit covers Lemma `lem:tangent`, equation (6.4), and Proposition
`prop:completed-local` in `Vasiu_integral_models_streamlined.tex`.

## 1. Vasiu-specific geometric input

* The group-adapted deformation is constructed from a formally smooth slice
  through the identity of the reductive stabilizer, transverse to the Hodge
  parabolic. Crystalline Frobenius is twisted by its universal point; Faltings
  supplies the horizontal connection, and Grothendieck--Messing supplies the
  resulting abelian scheme.
* Its moduli map factors through the Hodge locus and induces the local map
  \[
  \theta:\widehat{\mathcal O}_{\mathcal N,y}\longrightarrow
  V_0[[x_1,\ldots,x_d]].
  \]
* Lemma `lem:tangent` identifies the tangent map using the smooth reductive
  integral stabilizer, the quotient `g_k / p_k`, and injectivity of the
  Kodaira--Spencer map.

These ingredients must eventually construct the `theta`, completeness, and
cotangent-surjectivity fields of `HodgeCompletedLocalPresentation`.

## 2. Standard complete-local algebra

This part is not Vasiu-specific.

1. Cotangent/tangent surjectivity for a local map of complete Noetherian local
   rings gives surjectivity of `theta` by the Cohen structure theorem/Nakayama
   argument. Pinned Mathlib does not package this theorem, so
   `CompleteLocalTangentSurjectivityPackage` isolates only this implication.
2. The kernel of a surjection to a domain is prime (`RingHom.ker_isPrime`).
3. In a domain, any nonzero kernel contains a non-zero-divisor. Mathlib's
   `ringKrullDim_succ_le_of_surjective` then gives the strict one-step Krull
   dimension drop directly. This is stronger than the requested Noetherian
   prime-quotient route and needs no dimension-drop package.
4. Equal finite dimensions contradict that drop, so the kernel is zero and the
   map is injective.
5. `AlgEquiv.ofBijective` turns the bijective algebra map into an algebra
   equivalence.
6. `Algebra.FormallySmooth.of_equiv` transports formal smoothness across that
   equivalence.

The completed-local-ring isomorphism is therefore a proved standard-algebra
conclusion, not a Vasiu-specific input.

## 3. Still-unformalized geometry

The current presentation records, but does not construct from crystalline
geometry:

* normality/domain properties of both completed local rings;
* their dimension computation and finiteness of Krull dimension;
* identification of the target with `V₀[[x₁,…,x_d]]`;
* formal smoothness of that multivariable power-series algebra over the base;
* the actual construction of `theta` and proof of its tangent-map property.

Pinned Mathlib's generic formal-smoothness transport theorem is available, but
the required formal-smoothness instance for the indicated completed
power-series target has not been supplied here.
