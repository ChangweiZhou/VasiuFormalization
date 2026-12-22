import RequestProject.Verified.ArithmeticalIdealLattice

/-!
# Finite products: the distributivity law of `n`-fold patching, and arithmeticity

`n`-fold Milnor patching over a closed cover `⨅ i, I i = ⊥` needs the
distributivity law

```
(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a),
```

which holds for every chart family over `R` exactly when the ideal lattice of
`R` is distributive, i.e. exactly when `R` is arithmetical
(`Ideal.sup_inf_le_iff_preValuationRing_localization`).  Among the criteria
already available for that is `Ideal.sup_inf_le_prod`, for a product of **two**
rings.  This file treats an arbitrary **finite product** `∀ i, R i`.

The tool is the componentwise description of the ideals of a finite product:

* `Ideal.piComponent J i` — the image of `J` under the `i`-th evaluation map;
* `Ideal.mem_iff_forall_mem_piComponent` — for a *finite* index type an element
  lies in `J` iff each of its components lies in the corresponding component
  ideal (the orthogonal idempotents `Pi.single i 1` reassemble it);
* `Ideal.piComponent_sup` and `Ideal.piComponent_inf` — taking components
  commutes with joins and with intersections.  For intersections this again
  uses the idempotents: a common value `a` of `y ∈ J` and `z ∈ K` at `i`
  produces the *same* element `Pi.single i a` of both ideals.

From these the two main results are immediate:

* `Ideal.sup_inf_le_pi` — **a finite product of rings with distributive ideal
  lattices has a distributive ideal lattice**, hence
  `FamilyIdealQuotientEqualizer.distributive_of_pi`: every chart family over
  such a product satisfies the distributivity law of `n`-fold patching;
* `Ideal.preValuationRing_localization_pi` — read through the characterization,
  **a finite product of arithmetical rings is arithmetical**.

`Ideal.sup_inf_le_of_ringEquiv` (transport of the law along an isomorphism of
bases) is recorded as well, since it is what lets the criterion be applied to
any base merely isomorphic to a finite product.
-/

namespace VasiuICM

universe u v w

namespace Ideal

variable {ι : Type u} [DecidableEq ι] {R : ι → Type v} [∀ i, CommRing (R i)]

/-- The `i`-th component of an ideal of a product ring: its image under the
`i`-th evaluation map. -/
def piComponent (J : Ideal (∀ i, R i)) (i : ι) : Ideal (R i) :=
  J.map (Pi.evalRingHom R i)

/-- Evaluation at a coordinate of a product ring is surjective. -/
theorem evalRingHom_surjective (i : ι) : Function.Surjective (Pi.evalRingHom R i) :=
  fun a => ⟨Function.update 0 i a, by simp⟩

/-- Multiplying by the `i`-th coordinate idempotent extracts the `i`-th
coordinate: `Pi.single i 1 * z = Pi.single i (z i)`. -/
theorem single_one_mul (z : ∀ i, R i) (i : ι) :
    Pi.single i 1 * z = Pi.single i (z i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

omit [DecidableEq ι] in
theorem mem_piComponent {J : Ideal (∀ i, R i)} {x : ∀ i, R i} (hx : x ∈ J) (i : ι) :
    x i ∈ piComponent J i :=
  _root_.Ideal.mem_map_of_mem _ hx

/-- **An element of a finite product lies in an ideal as soon as each of its
components lies in the corresponding component ideal.**  Reassembly uses the
orthogonal idempotents `Pi.single i 1`, and hence the finiteness of the index
type. -/
theorem mem_of_forall_mem_piComponent [Fintype ι] {J : Ideal (∀ i, R i)} {x : ∀ i, R i}
    (hx : ∀ i, x i ∈ piComponent J i) : x ∈ J := by
  choose y hy hxy using fun i =>
    (_root_.Ideal.mem_map_iff_of_surjective _ (evalRingHom_surjective (R := R) i)).mp (hx i)
  have h1 : ∀ i : ι, Pi.single i 1 * y i = Pi.single i (x i) := by
    intro i
    rw [single_one_mul]
    exact congrArg (Pi.single i) (hxy i)
  have hx' : x = ∑ i : ι, Pi.single i 1 * y i := by
    simp only [h1]
    exact (Finset.univ_sum_single x).symm
  rw [hx']
  exact _root_.Ideal.sum_mem _ fun i _ => _root_.Ideal.mul_mem_left _ _ (hy i)

/-- Membership in an ideal of a finite product is componentwise. -/
theorem mem_iff_forall_mem_piComponent [Fintype ι] {J : Ideal (∀ i, R i)} {x : ∀ i, R i} :
    x ∈ J ↔ ∀ i, x i ∈ piComponent J i :=
  ⟨fun hx => mem_piComponent hx, mem_of_forall_mem_piComponent⟩

omit [DecidableEq ι] in
/-- Components of a join are the joins of the components. -/
theorem piComponent_sup (J K : Ideal (∀ i, R i)) (i : ι) :
    piComponent (J ⊔ K) i = piComponent J i ⊔ piComponent K i :=
  _root_.Ideal.map_sup _ _ _

/-- Components of an intersection are the intersections of the components. -/
theorem piComponent_inf (J K : Ideal (∀ i, R i)) (i : ι) :
    piComponent (J ⊓ K) i = piComponent J i ⊓ piComponent K i := by
  refine le_antisymm
    (le_inf (_root_.Ideal.map_mono inf_le_left) (_root_.Ideal.map_mono inf_le_right)) ?_
  rintro a ⟨haJ, haK⟩
  obtain ⟨y, hy, hya⟩ :=
    (_root_.Ideal.mem_map_iff_of_surjective _ (evalRingHom_surjective (R := R) i)).mp haJ
  obtain ⟨z, hz, hza⟩ :=
    (_root_.Ideal.mem_map_iff_of_surjective _ (evalRingHom_surjective (R := R) i)).mp haK
  have hyi : y i = a := hya
  have hzi : z i = a := hza
  have hwy : Pi.single (M := R) i 1 * y = Pi.single i a := by rw [single_one_mul, hyi]
  have hwz : Pi.single (M := R) i 1 * z = Pi.single i a := by rw [single_one_mul, hzi]
  have hmem : Pi.single (M := R) i a ∈ J ⊓ K :=
    ⟨hwy ▸ _root_.Ideal.mul_mem_left _ _ hy, hwz ▸ _root_.Ideal.mul_mem_left _ _ hz⟩
  have hmap := _root_.Ideal.mem_map_of_mem (Pi.evalRingHom R i) hmem
  simpa [piComponent] using! hmap

/-- **The ideal lattice of a finite product of rings with distributive ideal
lattices is distributive.**  This generalizes `Ideal.sup_inf_le_prod` from two
factors to an arbitrary finite family. -/
theorem sup_inf_le_pi [Fintype ι]
    (h : ∀ (i : ι) (J K L : Ideal (R i)), (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (J K L : Ideal (∀ i, R i)) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L := by
  intro x hx
  refine mem_of_forall_mem_piComponent fun i => ?_
  rw [piComponent_sup, piComponent_inf]
  have hxi := mem_piComponent hx i
  rw [piComponent_inf, piComponent_sup, piComponent_sup] at hxi
  exact h i _ _ _ hxi

variable {A : Type v} {B : Type w} [CommRing A] [CommRing B]

/-- Distributivity of the ideal lattice transports along a ring isomorphism. -/
theorem sup_inf_le_of_ringEquiv (e : A ≃+* B)
    (h : ∀ J K L : Ideal A, (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (J K L : Ideal B) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L :=
  sup_inf_le_of_surjective (e : A →+* B) e.surjective h J K L

/-- **A finite product of arithmetical rings is arithmetical.**  Stated through
the characterization of distributive ideal lattices, so no localization of the
product has to be computed. -/
theorem preValuationRing_localization_pi [Fintype ι]
    (h : ∀ (i : ι) (P : Ideal (R i)) [P.IsPrime], PreValuationRing (Localization.AtPrime P))
    (Q : Ideal (∀ i, R i)) [Q.IsPrime] : PreValuationRing (Localization.AtPrime Q) :=
  sup_inf_le_iff_preValuationRing_localization.mp
    (sup_inf_le_pi fun i => sup_inf_le_iff_preValuationRing_localization.mpr (h i)) Q

end Ideal

namespace FamilyIdealQuotientEqualizer

variable {ι : Type u} {κ : Type w} [DecidableEq κ] [Fintype κ]
  {R : κ → Type v} [∀ i, CommRing (R i)]

/-- **Every chart family over a finite product of bases with distributive ideal
lattices satisfies the distributivity law of `n`-fold patching.** -/
theorem distributive_of_pi (I : ι → Ideal (∀ i, R i))
    (h : ∀ (i : κ) (J K L : Ideal (R i)), (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L)
    (a : ι) (s : Finset ι) :
    (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a) :=
  distributive_of_sup_inf_le I (Ideal.sup_inf_le_pi h) a s

end FamilyIdealQuotientEqualizer

end VasiuICM
