import RequestProject.Verified.FamilyIdealLocalDistributivity

/-!
# Distributivity of the ideal lattice is *exactly* arithmeticity

`RequestProject/Verified/FamilyIdealLocalDistributivity.lean` proves that the
distributivity law of `n`-fold Milnor patching,

```
(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a),
```

holds for *every* chart family over `R` if and only if the ideal lattice of `R`
is distributive (`FamilyIdealQuotientEqualizer.distributive_forall_iff_sup_inf_le`),
and gives sufficient criteria for the latter, among them the *local* one: it is
enough that the ideals of every localization `Localization.AtPrime P` are
totally ordered, i.e. that `R` is **arithmetical**.

This file proves the converse of that local criterion, so that the sufficient
condition becomes a characterization:

* `Ideal.span_le_total_of_sup_inf_le` — over a **local** ring a distributive
  ideal lattice forces any two principal ideals to be comparable.  This is the
  arithmetic heart: writing `a = u + (a+b)t` from the distributivity of
  `(a) ⊓ ((b) ⊔ (a+b))` and splitting on whether `t` or `1 - t` is a unit gives
  `a ∈ (b)` or `b ∈ (a)`.
* `Ideal.le_total_of_sup_inf_le` — hence *all* ideals of such a local ring are
  totally ordered, and `Ideal.preValuationRing_of_sup_inf_le` restates this as
  `PreValuationRing`.
* `Ideal.sup_inf_le_localization` — distributivity of the ideal lattice passes
  to every localization (every ideal of a localization is extended, and
  extension commutes with `⊔` and with `⊓`).
* `Ideal.sup_inf_le_iff_preValuationRing_localization` — **the
  characterization**: the ideal lattice of `R` is distributive **iff** every
  localization of `R` at a prime is a `PreValuationRing`.
* `FamilyIdealQuotientEqualizer.distributive_forall_iff_preValuationRing_localization`
  — consequently the distributivity law of `n`-fold patching holds for every
  chart family over `R` **iff** `R` is arithmetical; and
  `…exists_not_distributive_of_not_preValuationRing` — over a base that is not
  arithmetical some three-chart family violates the law.

It also records the stability of the condition under the operations the descent
performs on its bases:

* `Ideal.sup_inf_le_of_surjective` — distributivity descends along a surjective
  ring homomorphism, hence `Ideal.sup_inf_le_quotient` for every quotient
  `R ⧸ I` and `Ideal.preValuationRing_localization_quotient` for arithmeticity;
* `FamilyIdealQuotientEqualizer.distributive_of_quotient_base` — so the *chart
  bases* of a cover inherit the patching law from the global base.

So nothing is lost by the arithmetical criterion: it is not one sufficient
condition among others, it is the exact answer.
-/

namespace VasiuICM

universe u v

/-- In any lattice, the two forms of the distributive inequality agree: from
`(x ⊔ z) ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ z` one gets `x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem inf_sup_le_of_sup_inf_le {α : Type u} [Lattice α]
    (h : ∀ x y z : α, (x ⊔ z) ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ z) (x y z : α) :
    x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z) := by
  letI : DistribLattice α :=
    { (inferInstance : Lattice α) with
      le_sup_inf := by
        intro a b c
        simpa [sup_comm] using! h b c a }
  exact le_of_eq (inf_sup_left x y z)

namespace Ideal

variable {R : Type u} [CommRing R]

/-- **Over a local ring a distributive ideal lattice makes principal ideals
comparable.**  Distributivity applied to `(a) ⊓ ((b) ⊔ (a + b))` writes
`a = u + (a+b) t` with `u ∈ (a) ⊓ (b)`; if `t` is a unit this gives `b ∈ (a)`,
and if `1 - t` is a unit it gives `a ∈ (b)`. -/
theorem span_le_total_of_sup_inf_le [IsLocalRing R]
    (h : ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L) (a b : R) :
    a ∈ _root_.Ideal.span {b} ∨ b ∈ _root_.Ideal.span {a} := by
  have key : _root_.Ideal.span {a} ⊓ (_root_.Ideal.span {b} ⊔ _root_.Ideal.span {a + b})
      ≤ (_root_.Ideal.span {a} ⊓ _root_.Ideal.span {b})
          ⊔ (_root_.Ideal.span {a} ⊓ _root_.Ideal.span {a + b}) :=
    inf_sup_le_of_sup_inf_le h _ _ _
  have ha : a ∈ _root_.Ideal.span {a} ⊓ (_root_.Ideal.span {b} ⊔ _root_.Ideal.span {a + b}) := by
    refine Submodule.mem_inf.mpr ⟨_root_.Ideal.subset_span rfl, Submodule.mem_sup.mpr ?_⟩
    exact ⟨-b, Submodule.neg_mem _ (_root_.Ideal.subset_span rfl), a + b,
      _root_.Ideal.subset_span rfl, by ring⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (key ha)
  rw [Submodule.mem_inf] at hu hv
  obtain ⟨t, ht⟩ := _root_.Ideal.mem_span_singleton.mp hv.2
  have h1 : u + (a + b) * t = a := by rw [← ht]; exact huv
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self t with htu | htu
  · right
    have hb : t * b = a - u - t * a := by linear_combination h1
    have hmem : t * b ∈ _root_.Ideal.span {a} := by
      rw [hb]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _ (_root_.Ideal.subset_span rfl) hu.1)
        (_root_.Ideal.mul_mem_left _ _ (_root_.Ideal.subset_span rfl))
    obtain ⟨w, hw⟩ := htu.exists_left_inv
    have := _root_.Ideal.mul_mem_left (_root_.Ideal.span {a}) w hmem
    simpa [← mul_assoc, hw] using! this
  · left
    have ha' : (1 - t) * a = u + t * b := by linear_combination -h1
    have hmem : (1 - t) * a ∈ _root_.Ideal.span {b} := by
      rw [ha']
      exact Submodule.add_mem _ hu.2
        (_root_.Ideal.mul_mem_left _ _ (_root_.Ideal.subset_span rfl))
    obtain ⟨w, hw⟩ := htu.exists_left_inv
    have := _root_.Ideal.mul_mem_left (_root_.Ideal.span {b}) w hmem
    simpa [← mul_assoc, hw] using! this

/-- **Over a local ring a distributive ideal lattice is a chain.**  Comparability
of principal ideals propagates to all ideals. -/
theorem le_total_of_sup_inf_le [IsLocalRing R]
    (h : ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L) (I J : Ideal R) :
    I ≤ J ∨ J ≤ I := by
  by_cases hIJ : I ≤ J
  · exact Or.inl hIJ
  refine Or.inr fun b hb => ?_
  obtain ⟨a, haI, haJ⟩ := Set.not_subset.mp hIJ
  rcases span_le_total_of_sup_inf_le h a b with hab | hba
  · exact absurd ((_root_.Ideal.mem_span_singleton.mp hab).elim
      fun c hc => hc ▸ J.mul_mem_right c hb) haJ
  · exact (_root_.Ideal.mem_span_singleton.mp hba).elim fun c hc => hc ▸ I.mul_mem_right c haI

/-- A local ring with a distributive ideal lattice is a `PreValuationRing`. -/
theorem preValuationRing_of_sup_inf_le [IsLocalRing R]
    (h : ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L) :
    PreValuationRing R :=
  PreValuationRing.iff_ideal_total.mpr ⟨fun I J => le_total_of_sup_inf_le h I J⟩

/-- **Distributivity of the ideal lattice passes to localizations.**  Every
ideal of a localization is extended from `R`, and extension commutes with
finite joins and intersections. -/
theorem sup_inf_le_localization (M : Submonoid R) (S : Type v) [CommRing S]
    [Algebra R S] [IsLocalization M S]
    (h : ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (J K L : Ideal S) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L := by
  set f := algebraMap R S with hf
  have e : ∀ I : Ideal S, _root_.Ideal.map f (_root_.Ideal.comap f I) = I :=
    IsLocalization.map_comap M S
  calc (J ⊔ L) ⊓ (K ⊔ L)
      = _root_.Ideal.map f ((_root_.Ideal.comap f J ⊔ _root_.Ideal.comap f L)
          ⊓ (_root_.Ideal.comap f K ⊔ _root_.Ideal.comap f L)) := by
        rw [IsLocalization.map_inf M S, _root_.Ideal.map_sup, _root_.Ideal.map_sup, e, e, e]
    _ ≤ _root_.Ideal.map f ((_root_.Ideal.comap f J ⊓ _root_.Ideal.comap f K)
          ⊔ _root_.Ideal.comap f L) := _root_.Ideal.map_mono (h _ _ _)
    _ = (J ⊓ K) ⊔ L := by
        rw [_root_.Ideal.map_sup, IsLocalization.map_inf M S, e, e, e]

/-- If the ideal lattice of `R` is distributive then every localization at a
prime is a `PreValuationRing`, i.e. `R` is arithmetical. -/
theorem preValuationRing_localization_of_sup_inf_le
    (h : ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (P : Ideal R) [P.IsPrime] : PreValuationRing (Localization.AtPrime P) :=
  preValuationRing_of_sup_inf_le
    (sup_inf_le_localization P.primeCompl (Localization.AtPrime P) h)

/-- **The ideal lattice of `R` is distributive if and only if `R` is
arithmetical**, i.e. iff the ideals of every localization at a prime are totally
ordered.  The `←` direction is
`Ideal.sup_inf_le_of_preValuationRing_localization`; the `→` direction is the
content of this file. -/
theorem sup_inf_le_iff_preValuationRing_localization :
    (∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L) ↔
      ∀ (P : Ideal R) [P.IsPrime], PreValuationRing (Localization.AtPrime P) :=
  ⟨fun h P _ => preValuationRing_localization_of_sup_inf_le h P,
    fun h => sup_inf_le_of_preValuationRing_localization h⟩

/-- **Distributivity of the ideal lattice descends along a surjective ring
homomorphism.**  Every ideal of the target is extended from its contraction and
contraction turns joins of ideals of the target into joins, so the law may be
tested upstairs. -/
theorem sup_inf_le_of_surjective {S : Type v} [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f)
    (h : ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (J K L : Ideal S) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L := by
  intro x hx
  obtain ⟨y, rfl⟩ := hf x
  have hcomap : ∀ A B : Ideal S,
      _root_.Ideal.comap f (A ⊔ B) = _root_.Ideal.comap f A ⊔ _root_.Ideal.comap f B := by
    intro A B
    have hker : RingHom.ker f ≤ _root_.Ideal.comap f A ⊔ _root_.Ideal.comap f B :=
      le_sup_of_le_left fun z hz => by
        simp [_root_.Ideal.mem_comap, (by simpa [RingHom.mem_ker] using! hz : f z = 0)]
    have hmap : _root_.Ideal.map f (_root_.Ideal.comap f A ⊔ _root_.Ideal.comap f B) = A ⊔ B := by
      rw [_root_.Ideal.map_sup, _root_.Ideal.map_comap_of_surjective f hf,
        _root_.Ideal.map_comap_of_surjective f hf]
    calc _root_.Ideal.comap f (A ⊔ B)
        = _root_.Ideal.comap f
            (_root_.Ideal.map f (_root_.Ideal.comap f A ⊔ _root_.Ideal.comap f B)) := by
          rw [hmap]
      _ = _root_.Ideal.comap f A ⊔ _root_.Ideal.comap f B := by
          rw [_root_.Ideal.comap_map_of_surjective f hf]
          exact sup_eq_left.mpr hker
  have hy : y ∈ (_root_.Ideal.comap f J ⊔ _root_.Ideal.comap f L)
      ⊓ (_root_.Ideal.comap f K ⊔ _root_.Ideal.comap f L) := by
    rw [← hcomap, ← hcomap]
    exact Submodule.mem_inf.mpr ⟨hx.1, hx.2⟩
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Submodule.mem_sup.mp
      (h (_root_.Ideal.comap f J) (_root_.Ideal.comap f K) (_root_.Ideal.comap f L) hy)
  refine Submodule.mem_sup.mpr ⟨f u, Submodule.mem_inf.mpr ⟨hu.1, hu.2⟩, f v, hv, ?_⟩
  rw [← map_add, huv]

/-- **A quotient of a base with distributive ideal lattice again has one.**  In
the descent this says that the chart bases `R ⧸ I` inherit the hypothesis of
`n`-fold patching from the global base. -/
theorem sup_inf_le_quotient (I : Ideal R)
    (h : ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (J K L : Ideal (R ⧸ I)) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L :=
  sup_inf_le_of_surjective (_root_.Ideal.Quotient.mk I) Quotient.mk_surjective h J K L

/-- **Arithmeticity is inherited by quotients.**  Read off from the
characterization: no localization of the quotient has to be computed. -/
theorem preValuationRing_localization_quotient (I : Ideal R)
    (h : ∀ (P : Ideal R) [P.IsPrime], PreValuationRing (Localization.AtPrime P))
    (Q : Ideal (R ⧸ I)) [Q.IsPrime] : PreValuationRing (Localization.AtPrime Q) :=
  sup_inf_le_iff_preValuationRing_localization.mp
    (sup_inf_le_quotient I (sup_inf_le_iff_preValuationRing_localization.mpr h)) Q

end Ideal

namespace FamilyIdealQuotientEqualizer

variable {R : Type u} [CommRing R]

/-- **The distributivity law of `n`-fold patching holds for every chart family
over `R` if and only if `R` is arithmetical.**  Combining the sharpness result
`distributive_forall_iff_sup_inf_le` (three charts already force the full
lattice law) with the characterization of distributive ideal lattices, the
arithmetical criterion is not merely sufficient: it is exactly the class of
bases over which `n`-fold Milnor patching is unobstructed. -/
theorem distributive_forall_iff_preValuationRing_localization :
    (∀ (I : Fin 3 → Ideal R) (a : Fin 3) (s : Finset (Fin 3)),
        (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) ↔
      ∀ (P : Ideal R) [P.IsPrime], PreValuationRing (Localization.AtPrime P) :=
  distributive_forall_iff_sup_inf_le.trans Ideal.sup_inf_le_iff_preValuationRing_localization

/-- **The chart bases inherit the patching law from the global base.**  Every
chart family over a quotient `R ⧸ I` satisfies the distributivity law as soon as
the ideal lattice of `R` is distributive, so `n`-fold patching may be iterated
over the charts of a cover. -/
theorem distributive_of_quotient_base {ι : Type v} (I : Ideal R) (J : ι → Ideal (R ⧸ I))
    (h : ∀ A B C : Ideal R, (A ⊔ C) ⊓ (B ⊔ C) ≤ (A ⊓ B) ⊔ C)
    (a : ι) (s : Finset ι) :
    (⨅ i ∈ s, J i) ⊔ J a = ⨅ i ∈ s, (J i ⊔ J a) :=
  distributive_of_sup_inf_le J (Ideal.sup_inf_le_quotient I h) a s

/-- **Over a base that is not arithmetical the patching law genuinely fails.**
If some localization at a prime has two incomparable ideals, then some
three-chart family over `R` violates the distributivity law of `n`-fold
patching. -/
theorem exists_not_distributive_of_not_preValuationRing
    (h : ¬ ∀ (P : Ideal R) [P.IsPrime], PreValuationRing (Localization.AtPrime P)) :
    ∃ (I : Fin 3 → Ideal R) (a : Fin 3) (s : Finset (Fin 3)),
      (⨅ i ∈ s, I i) ⊔ I a ≠ ⨅ i ∈ s, (I i ⊔ I a) := by
  by_contra hcon
  push_neg at hcon
  exact h (distributive_forall_iff_preValuationRing_localization.mp hcon)

end FamilyIdealQuotientEqualizer

end VasiuICM
