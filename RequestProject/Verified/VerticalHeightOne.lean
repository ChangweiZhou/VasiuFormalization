import RequestProject.Reuse.PrimeHeightCompat
import Mathlib.Order.BourbakiWitt
import Mathlib.RingTheory.Ideal.Height
import RequestProject.Verified.AffineEtaleLocus

/-!
# Generic étaleness, verticality of the non-étale locus, and height-one primes
(protocol §8, §9, §10, deliverables 8, 9)

This file records the two structural facts the finite-cover elimination needs:

* **verticality** (protocol §8, deliverable 8): if `A → B` is étale away from the
  uniformizer `π`, then every non-étale prime of `B` contracts to a prime of `A`
  containing `π`;
* **height-one uniformizer primes are minimal over `(π)`** (protocol §10,
  deliverable 9): a height-one prime `𝔭` of a domain `A` containing a nonzero
  element `x` is minimal over `(x)`; applied to `x = π` this identifies `𝔭` with
  the generic point of an irreducible component of the special fibre `A/πA`.

Both are stated over the concrete ring extension `A → B` (with base DVR `V`).

## Notes

* Generic étaleness is stated as *étaleness at every prime not containing the
  image of `π`*, i.e. étaleness on the open complement `Spec B ∖ V(π)` of the
  special fibre.  This is the algebraic form of "the cover is étale after
  inverting the uniformizer `π`" that `GST` uses, and it refers directly to the
  concrete `EtaleAtPrime A B` of the fixed extension.  Verticality is then
  *derived*, not assumed — protocol §8 forbids assuming the branch locus vertical.
* The height-one minimality lemma is genuine commutative algebra (Krull height +
  minimal primes), independent of the previous abstract coheight lemma; it is
  connected to actual prime ideals of `A` as protocol §10 requires.
-/

namespace VasiuICM.Verified

/-! ## Generic étaleness and verticality of the non-étale locus (deliverable 8) -/

/-- **Generic étaleness away from the uniformizer** (protocol §8).

`A → B` (with base DVR `V`, uniformizer `π`) is *generically étale* if it is étale
at every prime `𝔮 ⊆ B` that does **not** contain the image of `π`, i.e. étale on
the open complement of the special fibre `V(π)`.  This is the algebraic form of
"étale after inverting `π`", stated directly in terms of the concrete
`EtaleAtPrime A B` of the fixed extension. -/
def GenericallyEtaleAwayUniformizer
    (V A B : Type*) [CommRing V] [CommRing A] [CommRing B]
    [Algebra V B] [Algebra A B] (π : V) : Prop :=
  ∀ (q : Ideal B) [q.IsPrime], algebraMap V B π ∉ q → EtaleAtPrime A B q

/-- **Non-étale primes are vertical** (protocol §8, deliverable 8).

If `A → B` is generically étale away from `π`, then any prime `𝔮 ⊆ B` at which the
cover is **not** étale contracts to a prime `𝔭 = 𝔮 ∩ A` of `A` that contains the
image of `π`.  Equivalently, the non-étale locus lies over the special fibre.

The proof is a direct contrapositive of generic étaleness: if `π ∉ 𝔭` then, by the
scalar tower `V → A → B`, the image of `π` in `B` lies outside `𝔮`, so generic
étaleness makes `𝔮` étale — contradiction.  No verticality is assumed; it is
derived. -/
theorem nonEtalePrime_contains_uniformizer
    {V A B : Type*} [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    {π : V} (hGen : GenericallyEtaleAwayUniformizer V A B π)
    {q : Ideal B} [q.IsPrime] (hq : ¬ EtaleAtPrime A B q) :
    algebraMap V A π ∈ q.comap (algebraMap A B) := by
  by_contra h
  rw [Ideal.mem_comap] at h
  apply hq
  apply hGen
  rwa [IsScalarTower.algebraMap_apply V A B π]

/-! ## Height-one primes containing the uniformizer (deliverable 9) -/

/-
**A height-one prime containing a nonzero element is minimal over it**
(protocol §10, deliverable 9).

Let `A` be an integral domain and `𝔭` a prime of height `1` containing a nonzero
element `x`.  Then `𝔭` is minimal over the principal ideal `(x)`.

Proof: `(x) ≤ 𝔭`, so some minimal prime `𝔭'` of `(x)` satisfies `𝔭' ≤ 𝔭`.  As `A`
is a domain and `x ≠ 0` lies in `𝔭'`, we have `⊥ < 𝔭'`, so `height 𝔭' ≥ 1`.  If
`𝔭' < 𝔭` strictly, then `height 𝔭' + 1 ≤ height 𝔭 = 1`, forcing `height 𝔭' = 0`,
a contradiction.  Hence `𝔭' = 𝔭`, so `𝔭` is minimal over `(x)`.

Applied to `x = algebraMap V A π`, this identifies a height-one prime containing
the uniformizer with the generic point of an irreducible component of the special
fibre `Spec (A/πA)`.
-/
theorem heightOnePrimeContainingElement_isMinimalOver
    {A : Type*} [CommRing A] [IsDomain A] {p : Ideal A} [hp : p.IsPrime]
    (hpH : p.height = 1) {x : A} (hx : x ≠ 0) (hxp : x ∈ p) :
    p ∈ (Ideal.span {x}).minimalPrimes := by
  obtain ⟨q, hq⟩ : ∃ q : Ideal A, q ∈ (Ideal.span {x}).minimalPrimes ∧ q ≤ p := by
    apply_rules [ Ideal.exists_minimalPrimes_le ];
    exact Ideal.span_le.mpr ( Set.singleton_subset_iff.mpr hxp );
  have hq_prime : q.IsPrime := by
    exact hq.1.1.1
  have hq_ne_bot : q ≠ ⊥ := by
    intro hq_bot
    have hx_in_q : x ∈ q := by
      exact hq.1.1.2 ( Ideal.subset_span ( Set.mem_singleton x ) )
    simp_all +decide
  have hq_height : q.primeHeight ≥ 1 := by
    have hq_height : q.primeHeight ≥ (⊥ : Ideal A).primeHeight + 1 := by
      apply Ideal.primeHeight_add_one_le_of_lt; exact lt_of_le_of_ne (bot_le) (Ne.symm hq_ne_bot);
    exact le_trans ( by simp +decide ) hq_height
  have hq_eq_p : q = p := by
    have hq_lt_p : q < p → q.primeHeight + 1 ≤ p.primeHeight := by
      apply_rules [ Ideal.primeHeight_add_one_le_of_lt ];
    have hq_eq_p : q.primeHeight ≤ 1 := by
      rw [ ← hpH, Ideal.height_eq_primeHeight ];
      apply Ideal.primeHeight_mono hq.right;
    cases hq_eq_p.eq_or_lt <;> simp_all +decide [ Ideal.height_eq_primeHeight ];
    all_goals first
      | exact le_antisymm hq.2 ( by contrapose! hq_lt_p; exact lt_of_le_of_ne hq.2 ( by aesop ) )
      | grind
  aesop

/-- **Height-one primes containing the uniformizer are minimal over `(π)`**
(protocol §10, deliverable 9).

Specialization of `heightOnePrimeContainingElement_isMinimalOver` to the image of
the uniformizer `π` of the base DVR `V`, over a domain `A` flat/faithful over `V`
(so that `algebraMap V A π ≠ 0`).  A height-one prime `𝔭 ⊆ A` containing `π` is
minimal over `(π)`, i.e. is a generic point of an irreducible component of the
special fibre. -/
theorem heightOnePrimeContainingUniformizer_isMinimalOver
    {V A : Type*} [CommRing V] [CommRing A] [IsDomain A] [Algebra V A]
    {π : V} (hπ : algebraMap V A π ≠ 0)
    {p : Ideal A} [p.IsPrime] (hpH : p.height = 1)
    (hπp : algebraMap V A π ∈ p) :
    p ∈ (Ideal.span {algebraMap V A π}).minimalPrimes :=
  heightOnePrimeContainingElement_isMinimalOver hpH hπ hπp

end VasiuICM.Verified