import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic

/-!
# The equalizer of an arbitrary family of ideal quotients

`TwoIdealQuotientEqualizer` shows that for two ideals `I, J` of a commutative
ring `R` the quotient `R ⧸ (I ⊓ J)` is the fibre product of `R ⧸ I` and
`R ⧸ J` over `R ⧸ (I ⊔ J)`: compatible chartwise data over a two-chart closed
cover always descends to the base.

For a family `(I i)` of more than two ideals this is **no longer automatic**:
compatible families over the pairwise overlaps descend if and only if the
family satisfies a distributivity law.  This file records the general picture:

* `Compatible I` — the subring of `∀ i, R ⧸ I i` of families agreeing on every
  pairwise overlap `R ⧸ (I i ⊔ I j)`;
* `fromBase I : R →+* Compatible I`, with `ker_fromBase : ker = ⨅ i, I i`, so
  the map is injective exactly under the closed-cover condition
  `⨅ i, I i = ⊥`;
* `exists_representative_of_compatible` — the `n`-fold patching theorem: under
  the distributivity hypothesis
  `(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)` every compatible family is
  represented on every finite set of charts;
* `fromBase_surjective_of_distributive` and `baseEquivCompatible` — for a
  finite index type this makes `R` the equalizer of the family;
* `sup_iInf_eq_of_card_le_one`, `sup_iInf_eq_of_mem` and
  `distributive_of_exhaustive` — the distributivity hypothesis is automatic for
  a two-chart family, so the general theorem specializes to the known
  two-chart statement.

This is the base-ring half of `n`-fold closed-cover (Milnor) patching.  The
distributivity hypothesis is not removable: `FamilyPatchingObstruction` (in
`RequestProject/Concrete/FamilyPatchingObstruction.lean`) exhibits a
three-ideal family with `⨅ i, I i = ⊥` for which `fromBase` is not
surjective.
-/

namespace VasiuICM

universe u v

namespace FamilyIdealQuotientEqualizer

variable {R : Type u} [CommRing R] {ι : Type v} (I : ι → Ideal R)

/-- The canonical map from the `i`-th quotient to the `(i, j)` overlap. -/
noncomputable def toOverlapLeft (i j : ι) : (R ⧸ I i) →+* (R ⧸ (I i ⊔ I j)) :=
  Ideal.Quotient.factor le_sup_left

/-- The canonical map from the `j`-th quotient to the `(i, j)` overlap. -/
noncomputable def toOverlapRight (i j : ι) : (R ⧸ I j) →+* (R ⧸ (I i ⊔ I j)) :=
  Ideal.Quotient.factor le_sup_right

@[simp]
theorem toOverlapLeft_mk (i j : ι) (r : R) :
    toOverlapLeft I i j (Ideal.Quotient.mk (I i) r) =
      Ideal.Quotient.mk (I i ⊔ I j) r := rfl

@[simp]
theorem toOverlapRight_mk (i j : ι) (r : R) :
    toOverlapRight I i j (Ideal.Quotient.mk (I j) r) =
      Ideal.Quotient.mk (I i ⊔ I j) r := rfl

/-- Families of chartwise classes agreeing on every pairwise overlap. -/
def Compatible : Subring (∀ i, R ⧸ I i) where
  carrier := {x | ∀ i j, toOverlapLeft I i j (x i) = toOverlapRight I i j (x j)}
  zero_mem' := by intro i j; simp
  one_mem' := by intro i j; simp
  add_mem' := by
    intro a b ha hb i j
    simpa only [Pi.add_apply, map_add] using! congrArg₂ (· + ·) (ha i j) (hb i j)
  mul_mem' := by
    intro a b ha hb i j
    simpa only [Pi.mul_apply, map_mul] using! congrArg₂ (· * ·) (ha i j) (hb i j)
  neg_mem' := by
    intro a ha i j
    simpa only [Pi.neg_apply, map_neg] using! congrArg Neg.neg (ha i j)

/-- The canonical compatible family attached to an element of `R`. -/
noncomputable def fromBase : R →+* Compatible I where
  toFun r := ⟨fun i => Ideal.Quotient.mk (I i) r, by intro i j; rfl⟩
  map_one' := by ext i; rfl
  map_mul' _ _ := by ext i; rfl
  map_zero' := by ext i; rfl
  map_add' _ _ := by ext i; rfl

@[simp]
theorem fromBase_apply (r : R) (i : ι) :
    (fromBase I r).1 i = Ideal.Quotient.mk (I i) r := rfl

/-- The kernel of the compatible-family map is the intersection of the
family. -/
theorem ker_fromBase : RingHom.ker (fromBase I) = ⨅ i, I i := by
  ext r
  constructor
  · intro hr
    have hval : ∀ i, Ideal.Quotient.mk (I i) r = 0 := by
      intro i
      have : (fromBase I r).1 = (0 : Compatible I).1 := congrArg Subtype.val hr
      exact congrFun this i
    exact (Submodule.mem_iInf _).mpr fun i =>
      Ideal.Quotient.eq_zero_iff_mem.mp (hval i)
  · intro hr
    apply Subtype.ext
    funext i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Submodule.mem_iInf _).mp hr i)

/-- Under the closed-cover condition the compatible-family map is injective. -/
theorem fromBase_injective (hbot : ⨅ i, I i = ⊥) :
    Function.Injective (fromBase I) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have : r ∈ RingHom.ker (fromBase I) := hr
  rw [ker_fromBase, hbot] at this
  simpa using! this

/-- **`n`-fold patching of the base ring.**  Under the distributivity law
`(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)`, every family of chartwise
classes that agrees on the pairwise overlaps is represented by a single
element of `R` on every finite set of charts. -/
theorem exists_representative_of_compatible
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (x : ∀ i, R ⧸ I i)
    (hx : ∀ i j, toOverlapLeft I i j (x i) = toOverlapRight I i j (x j))
    (s : Finset ι) : ∃ r : R, ∀ i ∈ s, Ideal.Quotient.mk (I i) r = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x a)
      have hpair : ∀ i ∈ s, r - y ∈ I i ⊔ I a := by
        intro i hi
        have h1 : Ideal.Quotient.mk (I i ⊔ I a) r = Ideal.Quotient.mk (I i ⊔ I a) y := by
          calc Ideal.Quotient.mk (I i ⊔ I a) r
              = toOverlapLeft I i a (Ideal.Quotient.mk (I i) r) := rfl
            _ = toOverlapLeft I i a (x i) := by rw [hr i hi]
            _ = toOverlapRight I i a (x a) := hx i a
            _ = toOverlapRight I i a (Ideal.Quotient.mk (I a) y) := by rw [hy]
            _ = Ideal.Quotient.mk (I i ⊔ I a) y := rfl
        rw [← sub_eq_zero, ← map_sub] at h1
        exact Ideal.Quotient.eq_zero_iff_mem.mp h1
      have hmem : r - y ∈ (⨅ i ∈ s, I i) ⊔ I a := by
        rw [hdist a s]
        exact (Submodule.mem_iInf _).mpr fun i =>
          (Submodule.mem_iInf _).mpr fun hi => hpair i hi
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
      refine ⟨r - u, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have hru : r - u = y + v := by
          have hsum : r - y = u + v := huv.symm
          linear_combination hsum
        rw [hru, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero, hy]
      · have hui : u ∈ I i :=
          (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu i) hi
        rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hui, sub_zero]
        exact hr i hi

/-- For a finite family satisfying the distributivity law, every compatible
family of chartwise classes comes from the base ring. -/
theorem fromBase_surjective_of_distributive [Fintype ι]
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    Function.Surjective (fromBase I) := by
  classical
  intro x
  obtain ⟨r, hr⟩ :=
    exists_representative_of_compatible I hdist x.1 x.2 Finset.univ
  exact ⟨r, Subtype.ext (funext fun i => hr i (Finset.mem_univ i))⟩

/-- **The base ring is the equalizer of the family.**  For a finite closed
cover satisfying the distributivity law, `R` is exactly the ring of families
of chartwise classes agreeing on the pairwise overlaps. -/
noncomputable def baseEquivCompatible [Fintype ι] (hbot : ⨅ i, I i = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    R ≃+* Compatible I :=
  RingEquiv.ofBijective (fromBase I)
    ⟨fromBase_injective I hbot, fromBase_surjective_of_distributive I hdist⟩

@[simp]
theorem baseEquivCompatible_apply [Fintype ι] (hbot : ⨅ i, I i = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (r : R) : baseEquivCompatible I hbot hdist r = fromBase I r := rfl

/-! ## The distributivity law is automatic for at most two charts -/

/-- Distributivity holds trivially over a set of at most one chart. -/
theorem sup_iInf_eq_of_card_le_one (a : ι) (s : Finset ι) (hs : s.card ≤ 1) :
    (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp
  · have hsb : s = {b} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hb, fun c hc => Finset.card_le_one.mp hs c hc b hb⟩
    subst hsb
    simp

/-- Distributivity holds when the distinguished chart is one of the charts
being intersected. -/
theorem sup_iInf_eq_of_mem {a : ι} {s : Finset ι} (ha : a ∈ s) :
    (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a) := by
  have hle : (⨅ i ∈ s, I i) ≤ I a := by
    refine le_trans (iInf_le _ a) ?_
    exact iInf_le (fun (_ : a ∈ s) => I a) ha
  rw [sup_eq_right.mpr hle]
  refine le_antisymm (le_iInf fun i => le_iInf fun _ => le_sup_right) ?_
  refine le_trans (iInf_le _ a) ?_
  refine le_trans (iInf_le (fun (_ : a ∈ s) => I a ⊔ I a) ha) ?_
  simp

/-- **Two charts always patch.**  For an exhaustive two-element family of
charts the distributivity law holds, so the general `n`-fold patching theorem
specializes to the two-chart statement. -/
theorem distributive_of_exhaustive (left right : ι)
    (exhaustive : ∀ i : ι, i = left ∨ i = right) (a : ι) (s : Finset ι) :
    (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a) := by
  classical
  by_cases ha : a ∈ s
  · exact sup_iInf_eq_of_mem I ha
  · refine sup_iInf_eq_of_card_le_one I a s ?_
    refine Finset.card_le_one.mpr fun b hb c hc => ?_
    have hb' : b ≠ a := fun h => ha (h ▸ hb)
    have hc' : c ≠ a := fun h => ha (h ▸ hc)
    rcases exhaustive a with rfl | rfl
    · rcases exhaustive b with rfl | rfl
      · exact absurd rfl hb'
      · rcases exhaustive c with rfl | rfl
        · exact absurd rfl hc'
        · rfl
    · rcases exhaustive b with rfl | rfl
      · rcases exhaustive c with rfl | rfl
        · rfl
        · exact absurd rfl hc'
      · exact absurd rfl hb'

end FamilyIdealQuotientEqualizer

end VasiuICM
