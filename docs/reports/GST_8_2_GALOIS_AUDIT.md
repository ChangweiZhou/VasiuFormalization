# `GST` §8.2.3 — Galois / pro-2 structure audit (protocol §13)

This file audits the **group-theoretic structure** of the finite cover in
A. Vasiu, *Generalized Serre–Tate Ordinary Theory* (`GST`, `GST_src/ST.tex`),
Corollary 8.2.3, and extracts the exact finite-level reduction that the
formalization needs.  Its purpose (protocol §13) is to make explicit that
Vasiu's cover is **not** an arbitrary finite morphism: it arises from a group
quotient and carries strong Galois / pro-2 structure, and this structure is what
propagates étaleness along the generic point of a special-fibre component.

The propagation itself is stated (unproved) as the `Open` interfaces
`VasiuICM.Open.GaloisPropagatesEtaleness` and
`VasiuICM.Open.SingleLiftGivesComponentwiseControl` in
`RequestProject/Open/GSTGaloisTower.lean`.

---

## 1. Where the group structure enters (ST.tex 2887–2891, and §8.2.4)

* Corollary 8.2.3 is stated under the hypothesis `p ≥ 3` and
  **`o := |Z(G^{sc})|` a power of `2`** (ST.tex ~2887).  Here `Z(G^{sc})` is the
  centre of the simply connected cover of the derived group; `G_1` is the
  quotient of the Hodge-type group by a subgroup of this centre.
* The cover `𝒩₁ → 𝒩` is (a finite level of) the tower obtained from the central
  isogeny `G^{sc} → G^{ad}`; its deck group at finite level is a **subquotient of
  `Z(G^{sc})`**, hence a **finite abelian 2-group** (because `o` is a power of 2).
* This is exactly why the local ramification analysis reduces to **Kummer theory
  of degree a power of 2** (`[Va3, Lem. 6.8.1]`, the local module already
  verified in `RequestProject/Verified/KummerValuation.lean` etc.), and why the
  simplest obstruction is the **quadratic** case `z² = u·π` (verified as
  `Verified.no_sqrt_unit_mul_uniformizer`).

## 2. The finite-level group-theoretic reduction

Extracted finite-level statement (the reduction to be formalized later):

1. **Finite Galois group.**  At a finite level the cover `Spec B → Spec A` is
   Galois with group `G` a finite **2-group** (a subquotient of `Z(G^{sc})`,
   `|Z(G^{sc})|` a power of 2).  `G` acts on `B` with `A = B^G`.
2. **Inertia at a height-one prime.**  For a height-one prime `𝔮 ⊆ B` over the
   generic point `𝔭` of a special-fibre component, the inertia subgroup
   `I(𝔮) ≤ G` measures ramification: the cover is étale at `𝔮` iff `I(𝔮)` is
   trivial.
3. **Nontrivial inertia in a finite 2-group has a quotient of order 2.**  If
   `I(𝔮) ≠ 1`, then (as `I(𝔮)` is a nontrivial finite 2-group) it has a normal
   subgroup of index 2, hence a surjection `I(𝔮) ↠ ℤ/2`.  This selects an
   **intermediate quadratic stage** of the cover ramified at `𝔮`.
4. **Intermediate invariant algebra.**  The order-2 quotient corresponds to an
   intermediate ring `A ⊆ B' ⊆ B` (invariants under the kernel), with
   `A ⊆ B'` a quadratic (degree-2) extension ramified at `𝔮`.
5. **Localization / completion of the quadratic stage.**  Completing/localizing
   at `𝔮` presents `B'_{𝔮}` over `A_{𝔭}` as a Kummer algebra
   `A_{𝔭}[Z]/(Z² − u·π^a)` with `0 < a < 2`, i.e. `a = 1` (the quadratic case).
6. **Quadratic Kummer contradiction.**  A Witt-vector (generic) lift of the
   quadratic stage supplies a root of `z² = u·π` over `Frac(A_{𝔭})`; the verified
   valuation obstruction (`Verified.no_sqrt_unit_mul_uniformizer`, and generally
   `Verified.generic_kummer_root_forces_exponent_zero`) forces `a = 0`,
   contradicting the ramification `a = 1`.  Hence `I(𝔮) = 1`: the cover is étale
   at `𝔮`.

## 3. Why "one étale point per component" is not enough (protocol §12 step 5)

An étale point somewhere over a component does **not** by itself exclude a
ramified point elsewhere over the same component.  Vasiu's argument uses the
**Galois** structure: the deck group `G` acts transitively on the primes over a
given base prime `𝔭`, so if the cover is étale at one prime `𝔮₁` over `𝔭`
(trivial inertia), then for any conjugate prime `𝔮₂ = σ·𝔮₁` the inertia
`I(𝔮₂) = σ I(𝔮₁) σ⁻¹` is also trivial, i.e. étaleness **propagates to every
branch above `𝔭`**.

This is precisely the content of the `Open` interface
`VasiuICM.Open.GaloisPropagatesEtaleness`; combined with a single Witt-vector
lift per component (Proposition 8.2.2 / `Open.OrdinaryLiftsDenseAffine`) it yields
the strong componentwise interface
`Verified.LiftedEtaleLocusMeetsEveryVerticalComponent`, via
`Open.SingleLiftGivesComponentwiseControl`.

## 4. The precise missing propagation lemma (protocol §13)

> **Missing lemma (Galois propagation of étaleness).**  Let `A → B` be a finite
> Galois extension with group `G` a finite 2-group, `A = B^G`.  Let `𝔮₁, 𝔮₂ ⊆ B`
> be primes lying over the same `𝔭 = 𝔮ᵢ ∩ A`, so `𝔮₂ = σ·𝔮₁` for some `σ ∈ G`
> (transitivity of the `G`-action on the fibre).  If `A → B` is étale at `𝔮₁`,
> then it is étale at `𝔮₂`.

Its Lean shape is `VasiuICM.Open.GaloisPropagatesEtaleness` (an `A_{𝔭}`-conjugacy
transport of `EtaleAtPrime`).  It is **not proved**; it is the exact statement to
discharge in a subsequent iteration, together with:

* transitivity of the `G`-action on primes over `𝔭` (`A = B^G`, `G` finite) — a
  standard fact (`Ideal.IsPrime` orbit under a finite group, cf. Mathlib's
  `MulAction` on the prime spectrum), to be located or proved;
* the reduction of nontrivial inertia in a finite 2-group to an order-2 quotient
  (`ℤ/2` sub­quotient), a purely group-theoretic fact;
* the identification of the quadratic stage's localization with the Kummer
  algebra `A_{𝔭}[Z]/(Z² − u·π)` — a globalization of the verified
  `Verified.LocalKummerPresentation`.

## 5. Scope note

Per protocol §13, the reduction is kept to the **pro-2 / finite 2-group** case
actually needed by `GST` (because `|Z(G^{sc})|` is a power of 2); it is **not**
generalized to arbitrary solvable covers.
