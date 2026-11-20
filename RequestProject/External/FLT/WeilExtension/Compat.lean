/-
Compatibility lemmas for the Weil-extension closure ported from Anthropic's
`fermats-last-theorem`, commit `6e837e75355538c7f80bab5b956861e86c4eacc2` (Apache-2.0,
Copyright 2026 Anthropic, PBC; see `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`).

The donor is built against a newer Mathlib (v4.33) than this project (v4.28).  This file supplies,
under the newer Mathlib names, the few lemmas the ported closure uses that the pinned Mathlib
does not have.  Each is proved here from the pinned API.
-/
import Mathlib

set_option autoImplicit false

section AssociatedPrimes

variable {R : Type*} [CommSemiring R] {I : Ideal R} {M : Type*} [AddCommMonoid M] [Module R M]

/-- Newer-Mathlib name: membership in `associatedPrimes` unfolds to `IsAssociatedPrime`. -/
theorem AssociatedPrimes.mem_iff : I ∈ associatedPrimes R M ↔ IsAssociatedPrime I M :=
  Iff.rfl

/-- Newer-Mathlib name: the defining characterization of an associated prime. -/
theorem isAssociatedPrime_iff :
    IsAssociatedPrime I M ↔ I.IsPrime ∧ ∃ x : M, I = (⊥ : Submodule R M).colon {x} :=
  Iff.rfl

end AssociatedPrimes

/-- Newer-Mathlib lemma (Nakayama): over a local ring, `M / xM` is nontrivial for a nontrivial
finite module `M` and `x` in the maximal ideal. -/
theorem nontrivial_quotSMulTop_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) : Nontrivial (QuotSMulTop x M) := by
  apply Submodule.Quotient.nontrivial_iff.2
  rw [← Submodule.ideal_span_singleton_smul, ne_comm]
  apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
  refine le_trans ?_ (IsLocalRing.maximalIdeal_le_jacobson _)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact hx

/-- Newer-Mathlib lemma: in `WithBot ℕ∞`, `n + 1 ≤ m ↔ n < m` for a natural number `n`. -/
theorem ENat.WithBot.add_one_le_iff {n : ℕ} {m : WithBot ℕ∞} :
    (n : WithBot ℕ∞) + 1 ≤ m ↔ (n : WithBot ℕ∞) < m := by
  induction m using WithBot.recBotCoe with
  | bot => simp
  | coe m =>
    have : ((n : WithBot ℕ∞) + 1) = (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := by
      rfl
    rw [this, WithBot.coe_le_coe, show ((n : WithBot ℕ∞)) = ((n : ℕ∞) : WithBot ℕ∞) from rfl,
      WithBot.coe_lt_coe]
    exact ENat.add_one_le_iff (ENat.coe_ne_top n)

/-- Newer-Mathlib lemma: the image of the maximal ideal under a surjection of local rings is the
maximal ideal. -/
theorem IsLocalRing.map_maximalIdeal_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) (hf : Function.Surjective f) :
    (IsLocalRing.maximalIdeal A).map f = IsLocalRing.maximalIdeal B := by
  haveI : IsLocalHom f := IsLocalHom.of_surjective f hf
  have hcomap : Ideal.comap f (IsLocalRing.maximalIdeal B) = IsLocalRing.maximalIdeal A :=
    ((IsLocalRing.local_hom_TFAE f).out 0 4).mp ‹IsLocalHom f›
  rw [← hcomap, Ideal.map_comap_of_surjective f hf]

/-- Newer-Mathlib lemma: an associated prime is the radical of the annihilator of an element
(in the pinned Mathlib it is that annihilator itself, and a prime ideal is radical). -/
theorem IsAssociatedPrime.eq_radical_colon {R : Type*} [CommSemiring R] {I : Ideal R}
    {M : Type*} [AddCommMonoid M] [Module R M] (h : IsAssociatedPrime I M) :
    ∃ z : M, I = ((⊥ : Submodule R M).colon {z}).radical := by
  obtain ⟨hp, z, hz⟩ := h
  exact ⟨z, by rw [← hz, hp.radical]⟩

/-- Newer-Mathlib name: localization and contraction of a prime disjoint from the submonoid. -/
theorem IsLocalization.under_map_of_isPrime_disjoint {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] {I : Ideal R} (hI : I.IsPrime)
    (hM : Disjoint (M : Set R) I) : (I.map (algebraMap R S)).under R = I :=
  IsLocalization.comap_map_of_isPrime_disjoint M S hI hM

/-- Newer-Mathlib lemma: along a surjective algebra map, the image of the complement of `p` is
the complement of a prime `P` lying over `p`. -/
theorem Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (P : Ideal S) (p : Ideal R) [p.IsPrime] [P.IsPrime] [P.LiesOver p]
    (hsurj : Function.Surjective (algebraMap R S)) :
    Algebra.algebraMapSubmonoid S p.primeCompl = P.primeCompl := by
  have hover : p = P.comap (algebraMap R S) := Ideal.LiesOver.over
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    intro h
    exact hr (by rw [hover]; exact h)
  · intro hs
    obtain ⟨r, rfl⟩ := hsurj s
    exact ⟨r, fun h => hs (by rw [hover] at h; exact h), rfl⟩
