import RequestProject.Verified.VerticalHeightOne

/-!
# Affine finite-level elimination: one finite algebra `A → B` (protocol §9, §11,
deliverables 10, 11)

This file assembles the **affine finite-level theorem** of the iteration protocol
over *one fixed finite ring extension* `A → B` (with base DVR `V`, uniformizer
`π`):

> `A → B` finite + generic étaleness + purity (a height-one branch prime) +
> vertical-component control (every branch above a special-fibre component is
> étale) ⟹ `A → B` is étale (`Algebra.Etale A B`; module-finiteness, when
> desired, is bundled separately as `IsFiniteEtaleAlgebra`).

Everything refers to the concrete extension `A → B` and to `EtaleAtPrime A B`.

## Interfaces (structured conditional inputs)

* `AffinePurityInput V A B π` (protocol §9, deliverable 10) — the *scheme-theoretic
  consequence of Zariski–Nagata purity* required by Vasiu: **if** the non-étale
  locus is nonempty, **then** it contains a prime whose base contraction has
  height one.  This is the exact codimension-one conclusion purity provides; it is
  *not* the (stronger, and to-be-derived) statement that a whole special-fibre
  component lies in the branch locus.  Purity itself remains a structured input for
  this iteration (see `Conditional/ZariskiNagataPurity.lean`).
* `LiftedEtaleLocusMeetsEveryVerticalComponent V A B π` (protocol §11, §12 step 5)
  — the *componentwise* interface: for **every** prime `𝔭` minimal over `(π)`
  (i.e. every generic point of the special fibre) and **every** prime `𝔮` of `B`
  over `𝔭`, the cover is étale at `𝔮`.  This is the faithful *strong* form
  demanded by protocol §12 step 5 ("every branch above the generic point is
  étale" / Galois-propagation), avoiding the topological error that one étale
  point on a component excludes all branching on that component.

## The theorem (deliverable 11)

`etale_of_purity_and_all_vertical_branches_etale` proves `Algebra.Etale A B`
(generic étaleness + purity + all branches over vertical components étale ⟹
étale; note the conclusion is `Algebra.Etale`, *not* module-finiteness) by the
argument of protocol §12:

1. it suffices (by the proved local-to-global theorem `etale_of_forall_etaleAtPrime`)
   to show `A → B` is étale at every prime;
2. if not, purity yields a non-étale prime `𝔮₀` whose contraction `𝔭₀` has height
   one;
3. generic étaleness makes `𝔭₀` contain `π` (`nonEtalePrime_contains_uniformizer`);
4. the height-one lemma identifies `𝔭₀` as minimal over `(π)`
   (`heightOnePrimeContainingUniformizer_isMinimalOver`), i.e. a special-fibre
   component;
5. the componentwise interface makes `𝔮₀` (a branch above that component) étale —
   contradicting its non-étaleness.

The Galois-propagation lemma actually needed to *establish*
`LiftedEtaleLocusMeetsEveryVerticalComponent` from a single Witt-vector lift is
stated (unproved, as an `Open` interface) in `Open/GSTGaloisTower.lean`.
-/

namespace VasiuICM.Verified

variable (V A B : Type*) [CommRing V] [CommRing A] [CommRing B]
  [Algebra V A] [Algebra V B] [Algebra A B]

/-- **Affine conditional purity input** (protocol §9, deliverable 10).

The scheme-theoretic consequence of Zariski–Nagata purity that Vasiu invokes,
stated over the concrete extension `A → B`: if the cover has *any* non-étale
prime, then it has a non-étale prime whose base contraction `𝔭 = 𝔮 ∩ A` has
**height one**.

This is the exact codimension-one conclusion; it does **not** assume the branch
locus is empty, nor that it contains an entire special-fibre component.  Purity
itself is not proved here — it is the interface to be discharged later. -/
structure AffinePurityInput (π : V) where
  /-- **Purity (height-one branch prime).**  A nonempty non-étale locus contains a
  non-étale prime whose base contraction has height one. -/
  branch_prime :
    (∃ (q : Ideal B) (_ : q.IsPrime), ¬ EtaleAtPrime A B q) →
    ∃ (q : Ideal B) (_ : q.IsPrime), ¬ EtaleAtPrime A B q ∧
      (q.comap (algebraMap A B)).height = 1

/-- **Componentwise vertical control** (protocol §11, §12 step 5).

For every prime `𝔭 ⊆ A` minimal over `(π)` (a generic point of the special fibre)
and every prime `𝔮 ⊆ B` lying over `𝔭`, the cover is étale at `𝔮`.

This is the strong, faithful interface required by protocol §12 step 5: *every*
branch above a special-fibre component is étale (as holds when the Witt-vector
lift extends along the whole component, or when the cover is Galois and étaleness
propagates to all conjugate points).  It is stronger than mere topological density
and avoids the error that one étale point excludes all branching on the
component. -/
def LiftedEtaleLocusMeetsEveryVerticalComponent (π : V) : Prop :=
  ∀ (p : Ideal A), p ∈ (Ideal.span {algebraMap V A π}).minimalPrimes →
    ∀ (q : Ideal B) [q.IsPrime], q.comap (algebraMap A B) = p → EtaleAtPrime A B q

variable {V A B}

/-- **Affine finite-level elimination theorem** (protocol §11, §12; deliverable 11).

Let `A → B` be a finitely presented extension of a domain `A` over a base DVR `V`
(uniformizer `π`, with `π` acting nontrivially, `algebraMap V A π ≠ 0`).  If

* `A → B` is **generically étale** away from `π` (`hGeneric`),
* the **purity** interface `AffinePurityInput` holds (`hPurity`), and
* the **componentwise vertical control** interface holds (`hLifted`),

then `A → B` is **étale** (`Algebra.Etale A B`).  This concludes only
`Algebra.Etale`; it does not by itself assert module-finiteness (bundle with
`IsFiniteEtaleAlgebra` when the finite étale cover is wanted).

The proof is the assembly described in this file's module docstring; it invokes
the proved local-to-global theorem `etale_of_forall_etaleAtPrime`, the proved
verticality theorem `nonEtalePrime_contains_uniformizer`, and the height-one
minimality lemma `heightOnePrimeContainingUniformizer_isMinimalOver`, and uses the
two structured interfaces for purity and componentwise control. -/
theorem etale_of_purity_and_all_vertical_branches_etale
    [IsDomain A] [IsScalarTower V A B] [Algebra.FinitePresentation A B]
    {π : V} (hπ : algebraMap V A π ≠ 0)
    (hGeneric : GenericallyEtaleAwayUniformizer V A B π)
    (hPurity : AffinePurityInput V A B π)
    (hLifted : LiftedEtaleLocusMeetsEveryVerticalComponent V A B π) :
    Algebra.Etale A B := by
  apply etale_of_forall_etaleAtPrime
  intro q hq
  by_contra hne
  obtain ⟨q0, hq0p, hq0ne, hheight⟩ := hPurity.branch_prime ⟨q, hq, hne⟩
  haveI := hq0p
  haveI hp0 : (q0.comap (algebraMap A B)).IsPrime := Ideal.IsPrime.comap _
  have hπp := nonEtalePrime_contains_uniformizer hGeneric hq0ne
  have hmin := heightOnePrimeContainingUniformizer_isMinimalOver hπ hheight hπp
  exact hq0ne (hLifted _ hmin q0 rfl)

end VasiuICM.Verified
