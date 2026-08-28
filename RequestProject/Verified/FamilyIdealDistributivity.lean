import RequestProject.Verified.FamilyAlgebraPatching
import RequestProject.Verified.FamilyModulePatching

/-!
# Pairwise comaximal charts always patch

`n`-fold Milnor patching over a closed cover `⨅ i, I i = ⊥` needs the
distributivity law

```
(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)
```

and that hypothesis is genuinely necessary: `FamilyPatchingObstruction`
exhibits a three-ideal exhaustive cover for which patching fails.  So far the
only supplied criterion for the law was the two-chart one
(`FamilyIdealQuotientEqualizer.distributive_of_exhaustive`).

This file supplies the first criterion valid for arbitrarily many charts:

* `FamilyIdealQuotientEqualizer.distributive_of_pairwise_isCoprime` — a family
  of **pairwise comaximal** ideals satisfies the distributivity law;
* `FamilyIdealQuotientEqualizer.baseEquivCompatibleOfPairwiseCoprime` — hence,
  over a finite exhaustive cover by pairwise comaximal ideals, the base ring is
  the equalizer of its chart quotients;
* `FamilyModulePatching.flatBaseEquivCompatibleSMulOfPairwiseCoprime` and
  `FamilyAlgebraPatching.flatAlgebraEquivCompatibleOfPairwiseCoprime` — the
  same for a flat module and a flat algebra, again with no distributivity
  hypothesis left.

Geometrically this is the case of a cover of `Spec R` by *disjoint* closed
subschemes — for instance the decomposition of a ring into its connected
components — where each chart is open as well as closed.  It is exactly the
`n`-chart situation in which patching is unobstructed.
-/

namespace VasiuICM

universe u v w

namespace FamilyIdealQuotientEqualizer

variable {R : Type u} [CommRing R] {ι : Type v} (I : ι → Ideal R)

/-- **Pairwise comaximal charts satisfy the distributivity law of `n`-fold
patching.**  If `i ≠ j` implies `I i ⊔ I j = ⊤`, then for every chart `a` and
every finite set `s` of charts,
`(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)`. -/
theorem distributive_of_pairwise_isCoprime
    (hco : ∀ i j : ι, i ≠ j → IsCoprime (I i) (I j)) (a : ι) (s : Finset ι) :
    (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a) := by
  classical
  by_cases ha : a ∈ s
  · exact sup_iInf_eq_of_mem I ha
  · have hcop : IsCoprime (I a) (⨅ i ∈ s, I i) :=
      Ideal.isCoprime_biInf fun j hj => hco a j (by rintro rfl; exact ha hj)
    have hleft : (⨅ i ∈ s, I i) ⊔ I a = ⊤ := by
      rw [sup_comm]; exact hcop.sup_eq
    have hright : (⨅ i ∈ s, (I i ⊔ I a)) = ⊤ := by
      refine le_antisymm le_top (le_iInf fun i => le_iInf fun hi => ?_)
      rw [(hco i a (by rintro rfl; exact ha hi)).sup_eq]
    rw [hleft, hright]

/-- **The base ring is the equalizer of a finite disjoint closed cover.**  For a
finite family of pairwise comaximal ideals with `⨅ i, I i = ⊥`, `R` is the ring
of families of chartwise classes agreeing on the pairwise overlaps. -/
noncomputable def baseEquivCompatibleOfPairwiseCoprime [Fintype ι]
    (hbot : ⨅ i, I i = ⊥) (hco : ∀ i j : ι, i ≠ j → IsCoprime (I i) (I j)) :
    R ≃+* Compatible I :=
  baseEquivCompatible I hbot (distributive_of_pairwise_isCoprime I hco)

/-- **Disjoint charts have trivial overlaps.**  For pairwise comaximal ideals
every family of chartwise classes is compatible, because each pairwise overlap
ring `R ⧸ (I i ⊔ I j)` with `i ≠ j` is the zero ring. -/
theorem compatible_eq_top_of_pairwise_isCoprime
    (hco : ∀ i j : ι, i ≠ j → IsCoprime (I i) (I j)) :
    Compatible I = ⊤ := by
  refine (Subring.eq_top_iff' _).2 fun x i j => ?_
  by_cases hij : i = j
  · subst hij; rfl
  · have htop : I i ⊔ I j = ⊤ := (hco i j hij).sup_eq
    have : Subsingleton (R ⧸ (I i ⊔ I j)) := Ideal.Quotient.subsingleton_iff.2 htop
    exact Subsingleton.elim _ _

/-- For a cover by pairwise disjoint charts the equalizer is the full product of
the chart quotients. -/
noncomputable def compatibleEquivPiOfPairwiseCoprime
    (hco : ∀ i j : ι, i ≠ j → IsCoprime (I i) (I j)) :
    Compatible I ≃+* (∀ i, R ⧸ I i) :=
  (RingEquiv.subringCongr (compatible_eq_top_of_pairwise_isCoprime I hco)).trans
    Subring.topEquiv

/-- **The disjoint-chart case is the Chinese remainder theorem.**  Over a finite
exhaustive cover by pairwise comaximal ideals the equalizer picture collapses to
the product decomposition `R ≃ ∏ i, R ⧸ I i`. -/
noncomputable def baseEquivPiOfPairwiseCoprime [Fintype ι]
    (hbot : ⨅ i, I i = ⊥) (hco : ∀ i j : ι, i ≠ j → IsCoprime (I i) (I j)) :
    R ≃+* (∀ i, R ⧸ I i) :=
  (baseEquivCompatibleOfPairwiseCoprime I hbot hco).trans
    (compatibleEquivPiOfPairwiseCoprime I hco)

end FamilyIdealQuotientEqualizer

namespace FamilyModulePatching

variable {R : Type u} [CommRing R] {ι : Type v} (I : ι → Ideal R)
variable {M : Type w} [AddCommGroup M] [Module R M]

/-- **`n`-chart Milnor patching for a flat module over a disjoint closed
cover.**  No distributivity hypothesis is needed when the chart ideals are
pairwise comaximal. -/
noncomputable def flatBaseEquivCompatibleSMulOfPairwiseCoprime [Fintype ι] [Module.Flat R M]
    (hbot : ⨅ i, I i = ⊥) (hco : ∀ i j : ι, i ≠ j → IsCoprime (I i) (I j)) :
    M ≃ₗ[R] Compatible (fun i => I i • (⊤ : Submodule R M)) :=
  flatBaseEquivCompatibleSMul I hbot
    (FamilyIdealQuotientEqualizer.distributive_of_pairwise_isCoprime I hco)

end FamilyModulePatching

namespace FamilyAlgebraPatching

variable {R : Type u} [CommRing R] {ι : Type v} (I : ι → Ideal R)
variable {A : Type w} [CommRing A] [Algebra R A]

/-- **`n`-chart Milnor patching for a flat algebra over a disjoint closed
cover.**  A flat `R`-algebra over a finite exhaustive cover by pairwise
comaximal ideals is the equalizer of its chart algebras `A ⧸ I i · A`. -/
noncomputable def flatAlgebraEquivCompatibleOfPairwiseCoprime [Fintype ι] [Module.Flat R A]
    (hbot : ⨅ i, I i = ⊥) (hco : ∀ i j : ι, i ≠ j → IsCoprime (I i) (I j)) :
    A ≃+* FamilyIdealQuotientEqualizer.Compatible (chartIdeal A I) :=
  flatAlgebraEquivCompatible I hbot
    (FamilyIdealQuotientEqualizer.distributive_of_pairwise_isCoprime I hco)

end FamilyAlgebraPatching

end VasiuICM
