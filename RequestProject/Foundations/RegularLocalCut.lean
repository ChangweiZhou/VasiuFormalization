import RequestProject.Foundations.RegularLocalRing

/-!
# Regularity ascends along a cut by a nonzerodivisor

`CURRENT_FRONTIER.md` (revision 5.25) records, as the single remaining
hypothesis of Va3 6.2.3's field `N` for the smooth test class
(`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_regularStalks`),
the implication

> smooth over a discrete valuation ring ⇒ regular local rings.

The arithmetic content of that implication is the passage from the *fibres* of a
scheme over the arithmetic base `O` of [Va3, 3.2.3] to the scheme itself: for a
flat morphism the uniformizer `ϖ` of `O` is a nonzerodivisor in every local ring
of the source, and cutting by it produces the local ring of the special fibre.
This file supplies the commutative algebra behind that passage:

* `VasiuICM.Foundations.embDim_le_quotient_succ` — cutting by one element of the
  maximal ideal drops the embedding dimension by at most one (the converse of
  the already available `embDim_quotient_succ_le`);
* `VasiuICM.Foundations.isRegularLocalRing_of_quotient_nonZeroDivisor` — **if
  `x ∈ m` is a nonzerodivisor and `R/(x)` is regular, then `R` is regular**;
* `VasiuICM.Foundations.isDomain_of_quotient_nonZeroDivisor_regular` — hence `R`
  is a domain, which is the form in which Va3 6.2.3's field `N` consumes
  regularity.

No `sorry`, no new axioms.
-/

open IsLocalRing

namespace VasiuICM.Foundations

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- **Cutting by one element of the maximal ideal drops the embedding dimension
by at most one.**

If `x ∈ m`, lift a minimal generating set of the maximal ideal of `R/(x)` to `R`
and adjoin `x`: the resulting set generates `m`, because its image generates the
maximal ideal of `R/(x)` and it contains the kernel `(x)` of the projection.

This is the converse bound to `VasiuICM.Foundations.embDim_quotient_succ_le`, and
is the embedding-dimension half of the regularity criterion
`VasiuICM.Foundations.isRegularLocalRing_of_quotient_nonZeroDivisor`. -/
lemma embDim_le_quotient_succ [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span ({x} : Set R))] :
    embDim R ≤ embDim (R ⧸ Ideal.span ({x} : Set R)) + 1 := by
  classical
  set I : Ideal R := Ideal.span ({x} : Set R) with hI
  set π : R →+* R ⧸ I := Ideal.Quotient.mk I with hπ
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨t, hcard, hspan⟩ := exists_span_eq_maximalIdeal (R := R ⧸ I)
  set lift : (R ⧸ I) → R := Function.surjInv hsurj with hlift
  have hliftπ : ∀ z : R ⧸ I, π (lift z) = z := fun z => Function.surjInv_eq hsurj z
  set s : Finset R := insert x (t.image lift) with hs
  -- the image of `s` generates the maximal ideal of the quotient
  have himg : (π '' (s : Set R)) = insert 0 (t : Set (R ⧸ I)) := by
    have hx0 : π x = 0 := by
      rw [hπ, Ideal.Quotient.eq_zero_iff_mem, hI]
      exact Ideal.subset_span rfl
    simp only [hs, Finset.coe_insert, Set.image_insert_eq, hx0, Finset.coe_image,
      Set.image_image, hliftπ, Set.image_id']
  have hmapeq : Ideal.map π (Ideal.span (s : Set R)) = Ideal.map π (maximalIdeal R) := by
    rw [Ideal.map_span, himg, Ideal.span_insert_zero, hspan,
      maximalIdeal_quotient_span_singleton hx]
  -- hence `s` generates the maximal ideal itself, since the kernel is contained in `(s)`
  have hker : RingHom.ker π = I := Ideal.mk_ker
  have hkerle : RingHom.ker π ≤ Ideal.span (s : Set R) := by
    rw [hker, hI, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span (by simp [hs])
  have hkerlem : RingHom.ker π ≤ maximalIdeal R := by
    rw [hker, hI, Ideal.span_le, Set.singleton_subset_iff]
    exact hx
  have hspans : Ideal.span (s : Set R) = maximalIdeal R := by
    have h1 := congrArg (Ideal.comap π) hmapeq
    rw [Ideal.comap_map_of_surjective π hsurj, Ideal.comap_map_of_surjective π hsurj,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hkerle, sup_eq_left.2 hkerlem] at h1
    exact h1
  have hcards : s.card ≤ embDim (R ⧸ I) + 1 := by
    have h1 : s.card ≤ (t.image lift).card + 1 := Finset.card_insert_le _ _
    have h2 : (t.image lift).card ≤ t.card := Finset.card_image_le
    omega
  exact le_trans (embDim_le_card_of_span_eq_top hspans) hcards

/-- **Regularity ascends along a cut by a nonzerodivisor**: if `x` is a
nonzerodivisor in the maximal ideal of a noetherian local ring `R` and the
quotient `R/(x)` is a regular local ring, then so is `R`.

Indeed, writing `d` for the common dimension and embedding dimension of `R/(x)`,
one has
`dim R = dim R/(x) + 1 = d + 1` (Mathlib's
`ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson`, valid
because `x` is a nonzerodivisor lying in the Jacobson radical `m`), whereas
`embDim R ≤ d + 1` by `embDim_le_quotient_succ` and `dim R ≤ embDim R` by Krull's
height theorem (`ringKrullDim_le_embDim`).  The three bounds force
`dim R = embDim R = d + 1`.

This is the arithmetic half of the remaining input of Va3 6.2.3's field `N`: for
a scheme flat over the arithmetic base `O` of [Va3, 3.2.3], a uniformizer of `O`
is a nonzerodivisor in every local ring, and the cut is the corresponding local
ring of the special fibre. -/
theorem isRegularLocalRing_of_quotient_nonZeroDivisor [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hnzd : x ∈ nonZeroDivisors R)
    [IsLocalRing (R ⧸ Ideal.span ({x} : Set R))]
    [IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R))] :
    IsRegularLocalRing R := by
  set I : Ideal R := Ideal.span ({x} : Set R) with hI
  set d : ℕ := embDim (R ⧸ I) with hd
  have hregq : ringKrullDim (R ⧸ I) = (d : WithBot ℕ∞) :=
    IsRegularLocalRing.ringKrullDim_eq_embDim
  have hsmul : IsSMulRegular R x := by
    intro a b hab
    have h : x * a = x * b := hab
    have hsub : (a - b) * x = 0 := by rw [sub_mul, mul_comm a x, mul_comm b x, h, sub_self]
    have h0 : a - b = 0 := (mem_nonZeroDivisors_iff.1 hnzd).2 _ hsub
    exact sub_eq_zero.1 h0
  have hjac : x ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hx
  have hdim : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hsmul hjac,
      ← hI, hregq]
    push_cast
    ring
  have hemb : embDim R ≤ d + 1 := embDim_le_quotient_succ hx
  have hkrull : ringKrullDim R ≤ (embDim R : WithBot ℕ∞) := ringKrullDim_le_embDim R
  have hle : (d + 1 : ℕ) ≤ embDim R := by
    have := hdim ▸ hkrull
    exact_mod_cast this
  have : embDim R = d + 1 := le_antisymm hemb hle
  exact ⟨by rw [hdim, this]⟩

/-- **Domain stalks from regularity of the cut** ([Va3, 3.2.1 2)] in the form
consumed by Va3 6.2.3's field `N`): if `x` is a nonzerodivisor in the maximal
ideal of a noetherian local ring `R` and `R/(x)` is regular, then `R` is a
domain.

Combines `isRegularLocalRing_of_quotient_nonZeroDivisor` with
`VasiuICM.Foundations.IsRegularLocalRing.isDomain`. -/
theorem isDomain_of_quotient_nonZeroDivisor_regular (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R) (hnzd : x ∈ nonZeroDivisors R)
    [IsLocalRing (R ⧸ Ideal.span ({x} : Set R))]
    [IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R))] :
    IsDomain R :=
  haveI := isRegularLocalRing_of_quotient_nonZeroDivisor hx hnzd
  IsRegularLocalRing.isDomain R

end VasiuICM.Foundations

/-! ## Soundness check -/

#print axioms VasiuICM.Foundations.embDim_le_quotient_succ
#print axioms VasiuICM.Foundations.isRegularLocalRing_of_quotient_nonZeroDivisor
#print axioms VasiuICM.Foundations.isDomain_of_quotient_nonZeroDivisor_regular
