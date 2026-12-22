import Mathlib

/-!
# Localization at a prime commutes with passing to a quotient

`CURRENT_FRONTIER.md` (revision 5.25) records, as the single remaining
hypothesis of Va3 6.2.3's field `N` for the smooth test class
(`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_regularStalks`),
the implication

> smooth over a discrete valuation ring ⇒ regular local rings.

Its proof passes from a local ring of the *special fibre* of an `O`-scheme to the
local ring of the scheme itself.  The comparison of the two rings is the purely
algebraic statement proved here: for an ideal `I ≤ p` of `A`, cutting the local
ring `A_p` by `I` gives the local ring of `A ⧸ I` at the image of `p`.

## Contents (no `sorry`, no new axioms)

* `VasiuICM.Foundations.isPrime_map_quotientMk` — the image of `p` in `A ⧸ I` is
  prime.
* `VasiuICM.Foundations.isLocalization_quotient_map` — a localization of `A`
  stays a localization after cutting by an ideal of `A`.
* `VasiuICM.Foundations.quotientAtPrimeEquiv` — the ring isomorphism
  `A_p ⧸ I·A_p ≃+* (A ⧸ I)_{p/I}`.
-/

universe u

namespace VasiuICM.Foundations

variable {A : Type u} [CommRing A]

/-- The image of a prime ideal `p` under the projection `A → A ⧸ I` is prime, when
`I ≤ p`.  Used to form the local ring of the special fibre in the regularity
criterion for schemes smooth over the arithmetic base of [Va3, 3.2.3]. -/
theorem isPrime_map_quotientMk (I p : Ideal A) [hp : p.IsPrime] (hIp : I ≤ p) :
    (p.map (Ideal.Quotient.mk I)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

/-- **Cutting a localization by an ideal gives a localization of the cut ring**:
if `S = M⁻¹A` then `S ⧸ I·S` is the localization of `A ⧸ I` at the image of `M`.

This is the ring-theoretic core of the comparison between the local rings of the
special fibre of an `O`-scheme and the cuts of the local rings of the scheme. -/
theorem isLocalization_quotient_map (M : Submonoid A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization M S] (I : Ideal A) :
    IsLocalization (M.map (Ideal.Quotient.mk I)) (S ⧸ I.map (algebraMap A S)) where
  map_units := by
    rintro ⟨y, a, ha, rfl⟩
    exact (IsLocalization.map_units S ⟨a, ha⟩).map (Ideal.Quotient.mk (I.map (algebraMap A S)))
  surj := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M x
    refine ⟨⟨Ideal.Quotient.mk I a, ⟨Ideal.Quotient.mk I s, ⟨s, s.2, rfl⟩⟩⟩, ?_⟩
    have hq := congrArg (Ideal.Quotient.mk (I.map (algebraMap A S))) h
    simpa using! hq
  exists_of_eq := by
    intro x y h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h2 : Ideal.Quotient.mk (I.map (algebraMap A S)) (algebraMap A S a)
        = Ideal.Quotient.mk (I.map (algebraMap A S)) (algebraMap A S b) := h
    have hsub : algebraMap A S (a - b) ∈ I.map (algebraMap A S) := by
      rw [map_sub]
      exact Ideal.Quotient.eq.1 h2
    obtain ⟨m, hm, hmem⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I (a - b)).1 hsub
    refine ⟨⟨Ideal.Quotient.mk I m, ⟨m, hm, rfl⟩⟩, ?_⟩
    have hmul : Ideal.Quotient.mk I (m * a) = Ideal.Quotient.mk I (m * b) := by
      rw [Ideal.Quotient.eq]
      simpa [mul_sub] using! hmem
    simpa using! hmul

/-- **Localization at a prime commutes with quotients**: for `I ≤ p` the quotient
of the local ring `A_p` by the extension of `I` is the local ring of `A ⧸ I` at
the image `q` of `p`.

This is the comparison used to identify the local rings of the special fibre of
an `O`-scheme with the cuts of the local rings of the scheme, the geometric step
behind Va3 6.2.3's field `N`. -/
theorem quotientAtPrimeEquiv (I p : Ideal A) [hp : p.IsPrime] (hIp : I ≤ p)
    (q : Ideal (A ⧸ I)) [hq : q.IsPrime] (hqp : q = p.map (Ideal.Quotient.mk I)) :
    Nonempty ((Localization.AtPrime p ⧸ I.map (algebraMap A (Localization.AtPrime p))) ≃+*
      Localization.AtPrime q) := by
  have hcomap : q.comap (Ideal.Quotient.mk I) = p := by
    rw [hqp, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hIp]
  have hmap : p.primeCompl.map (Ideal.Quotient.mk I) = q.primeCompl := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨b, hb, hba⟩ hmem
      refine hb ?_
      have hb' : Ideal.Quotient.mk I b ∈ q := hba ▸ hmem
      rwa [← Ideal.mem_comap, hcomap] at hb'
    · intro hx
      refine ⟨a, ?_, rfl⟩
      intro hmem
      exact hx (by rw [← hcomap] at hmem; exact hmem)
  haveI : IsLocalization q.primeCompl
      (Localization.AtPrime p ⧸ I.map (algebraMap A (Localization.AtPrime p))) := by
    rw [← hmap]
    exact isLocalization_quotient_map p.primeCompl (Localization.AtPrime p) I
  exact ⟨(IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime p ⧸ I.map (algebraMap A (Localization.AtPrime p)))
    (Localization.AtPrime q)).toRingEquiv⟩

end VasiuICM.Foundations

/-! ## Soundness check -/

#print axioms VasiuICM.Foundations.isLocalization_quotient_map
#print axioms VasiuICM.Foundations.quotientAtPrimeEquiv
