import RequestProject.Verified.FamilyIdealIdempotentDistributivity
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.Data.Fin.VecNotation

/-!
# Local and product criteria for the distributivity law of `n`-fold patching

`n`-fold Milnor patching over a closed cover `⨅ i, I i = ⊥` needs the
distributivity law

```
(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)
```

and `RequestProject/Concrete/FamilyPatchingObstruction.lean` shows the
hypothesis cannot be dropped.  The general engine
`FamilyIdealQuotientEqualizer.distributive_of_sup_inf_le` reduces it to
distributivity of the *ideal lattice* of the base, and the criteria available
so far for that were: a Dedekind base, or conditions on the chart family
itself (two charts, pairwise comaximal, idempotent, chain).

This file adds two criteria for the base that are of a different nature.

* `Ideal.sup_inf_le_of_localization_maximal` — **distributivity of the ideal
  lattice is a local property**: it may be checked on the localizations at the
  maximal ideals.  The proof uses that localization commutes with finite
  intersections of ideals (`IsLocalization.map_inf`) as well as with joins, so
  both sides of the inequality localize correctly, and then
  `Ideal.le_of_localization_maximal`.
* `Ideal.sup_inf_le_of_preValuationRing_localization` — hence an
  **arithmetical ring**, one whose localization at every maximal ideal has
  totally ordered ideals (a valuation ring in the domain case), has a
  distributive ideal lattice.  This covers Prüfer domains, hence in particular
  non-Noetherian bases that are not Dedekind.
* `Ideal.sup_inf_le_prod` — the ideal lattice of a **product** of two rings
  with distributive ideal lattices is distributive; a product of Dedekind
  domains is never a domain, so this genuinely leaves the Dedekind criterion.

Each comes with its chart consequence
(`FamilyIdealQuotientEqualizer.distributive_of_localization_maximal`,
`…distributive_of_preValuationRing_localization`, `…distributive_of_prod`).
-/

namespace VasiuICM

universe u v w

/-- In any lattice, the distributivity inequality holds as soon as the two
"outer" elements are comparable. -/
theorem sup_inf_le_of_le_total {α : Type u} [Lattice α]
    (htot : ∀ J K : α, J ≤ K ∨ K ≤ J) (J K L : α) :
    (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L := by
  rcases htot J K with h | h
  · rw [inf_eq_left.mpr h]; exact inf_le_left
  · rw [inf_eq_right.mpr h]; exact inf_le_right

namespace Ideal

variable {R : Type u} [CommRing R]

/-- **Distributivity of the ideal lattice is a local property.**  If the ideal
lattice of every localization `Localization.AtPrime P` at a maximal ideal `P`
is distributive, then so is the ideal lattice of `R`. -/
theorem sup_inf_le_of_localization_maximal
    (h : ∀ (P : Ideal R) [P.IsPrime] (J K L : Ideal (Localization.AtPrime P)),
      (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (J K L : Ideal R) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L := by
  refine _root_.Ideal.le_of_localization_maximal fun P hP => ?_
  haveI : P.IsPrime := hP.isPrime
  rw [IsLocalization.map_inf P.primeCompl, _root_.Ideal.map_sup, _root_.Ideal.map_sup,
    _root_.Ideal.map_sup, IsLocalization.map_inf P.primeCompl]
  exact h P _ _ _

/-- **An arithmetical ring has a distributive ideal lattice.**  If the ideals
of every localization at a maximal ideal are totally ordered — for a domain,
if every such localization is a valuation ring, i.e. for a Prüfer domain —
then the ideal lattice of `R` is distributive. -/
theorem sup_inf_le_of_preValuationRing_localization
    (h : ∀ (P : Ideal R) [P.IsPrime], PreValuationRing (Localization.AtPrime P))
    (J K L : Ideal R) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L :=
  sup_inf_le_of_localization_maximal
    (fun P _ _ _ _ =>
      sup_inf_le_of_le_total
        (fun A B => (PreValuationRing.iff_ideal_total.mp (h P)).total A B) _ _ _)
    J K L

variable {S : Type v} [CommRing S]

/-- Componentwise intersection of product ideals. -/
theorem prod_inf_prod (I₁ I₂ : Ideal R) (J₁ J₂ : Ideal S) :
    _root_.Ideal.prod (I₁ ⊓ I₂) (J₁ ⊓ J₂)
      = _root_.Ideal.prod I₁ J₁ ⊓ _root_.Ideal.prod I₂ J₂ := by
  ext x; simp only [_root_.Ideal.mem_prod, Submodule.mem_inf, _root_.Ideal.mem_prod]; tauto

/-- Componentwise join of product ideals. -/
theorem prod_sup_prod (I₁ I₂ : Ideal R) (J₁ J₂ : Ideal S) :
    _root_.Ideal.prod (I₁ ⊔ I₂) (J₁ ⊔ J₂)
      = _root_.Ideal.prod I₁ J₁ ⊔ _root_.Ideal.prod I₂ J₂ := by
  have := (_root_.Ideal.idealProdEquiv (R := R) (S := S)).symm.map_sup (I₁, J₁) (I₂, J₂)
  simpa using! this

/-- **The ideal lattice of a product of two rings with distributive ideal
lattices is distributive.**  Since a nontrivial product is never a domain,
this criterion is not covered by the Dedekind one. -/
theorem sup_inf_le_prod
    (hR : ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (hS : ∀ J K L : Ideal S, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (J K L : Ideal (R × S)) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L := by
  rw [← (_root_.Ideal.idealProdEquiv (R := R) (S := S)).le_iff_le]
  simp only [map_sup, map_inf, Prod.le_def, Prod.fst_inf, Prod.snd_inf, Prod.fst_sup,
    Prod.snd_sup]
  exact ⟨hR _ _ _, hS _ _ _⟩

end Ideal

namespace FamilyIdealQuotientEqualizer

variable {R : Type u} [CommRing R] {ι : Type v}

/-- **A base whose localizations at the maximal ideals have distributive ideal
lattices satisfies the distributivity law of `n`-fold patching**, for an
arbitrary chart family. -/
theorem distributive_of_localization_maximal (I : ι → Ideal R)
    (h : ∀ (P : Ideal R) [P.IsPrime] (J K L : Ideal (Localization.AtPrime P)),
      (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (a : ι) (s : Finset ι) :
    (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a) :=
  distributive_of_sup_inf_le I (Ideal.sup_inf_le_of_localization_maximal h) a s

/-- **Every chart family over an arithmetical base satisfies the
distributivity law of `n`-fold patching.** -/
theorem distributive_of_preValuationRing_localization (I : ι → Ideal R)
    (h : ∀ (P : Ideal R) [P.IsPrime], PreValuationRing (Localization.AtPrime P))
    (a : ι) (s : Finset ι) :
    (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a) :=
  distributive_of_sup_inf_le I (Ideal.sup_inf_le_of_preValuationRing_localization h) a s

/-- **Every chart family over a product of two bases with distributive ideal
lattices satisfies the distributivity law of `n`-fold patching.** -/
theorem distributive_of_prod {S : Type w} [CommRing S] (I : ι → Ideal (R × S))
    (hR : ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (hS : ∀ J K L : Ideal S, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (a : ι) (s : Finset ι) :
    (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a) :=
  distributive_of_sup_inf_le I (Ideal.sup_inf_le_prod hR hS) a s

/-- **Sharpness of the lattice route.**  Conversely, if *every* three-chart
family over `R` satisfies the distributivity law of `n`-fold patching, then the
ideal lattice of `R` is distributive.  So the criteria that go through
`distributive_of_sup_inf_le` lose nothing: three charts already force the full
lattice law. -/
theorem sup_inf_le_of_distributive_forall
    (h : ∀ (I : Fin 3 → Ideal R) (a : Fin 3) (s : Finset (Fin 3)),
      (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (J K L : Ideal R) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L := by
  have key := h ![J, K, L] 2 (insert 0 {1})
  rw [Finset.iInf_insert, Finset.iInf_insert, Finset.iInf_singleton,
    Finset.iInf_singleton] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at key
  rw [key]

/-- **The distributivity law of `n`-fold patching holds for every chart family
over `R` if and only if the ideal lattice of `R` is distributive.** -/
theorem distributive_forall_iff_sup_inf_le :
    (∀ (I : Fin 3 → Ideal R) (a : Fin 3) (s : Finset (Fin 3)),
        (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) ↔
      ∀ J K L : Ideal R, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L :=
  ⟨fun h J K L => sup_inf_le_of_distributive_forall h J K L,
    fun h I => distributive_of_sup_inf_le I h⟩

end FamilyIdealQuotientEqualizer

end VasiuICM
