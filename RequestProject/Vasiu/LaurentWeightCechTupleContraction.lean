import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-! Literal Laurent-weight support and the insertion contraction for the
alternating deletion differential on tuple cochains. The ordered/alternating
finite-length subcomplex is a separate bridge, not asserted here. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable {R : Type u} [CommRing R] {N : ℕ}

def LaurentWeightAdmissible (e : Fin N → ℤ) {m : ℕ} (v : Fin m → Fin N) : Prop :=
  ∀ i, e i < 0 → i ∈ Set.range v

def LaurentWeightSupported (e : Fin N → ℤ) {m : ℕ}
    (c : (Fin m → Fin N) → R) : Prop :=
  ∀ v, ¬ LaurentWeightAdmissible e v → c v = 0

def tupleCechDifferential {m : ℕ} (c : (Fin m → Fin N) → R)
    (v : Fin (m + 1) → Fin N) : R :=
  ∑ j : Fin (m + 1), (-1 : R) ^ j.val * c (j.removeNth v)

def tupleCechInsert {m : ℕ} (k : Fin N)
    (c : (Fin (m + 1) → Fin N) → R) (v : Fin m → Fin N) : R :=
  c (Fin.cons k v)

lemma tuple_removeNth_cons_succ {m : ℕ} (k : Fin N)
    (v : Fin (m + 1) → Fin N) (j : Fin (m + 1)) :
    j.succ.removeNth (Fin.cons (α := fun _ => Fin N) k v) =
      Fin.cons (α := fun _ => Fin N) k (j.removeNth v) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.removeNth]
  · simp [Fin.removeNth, Fin.succ_succAbove_succ]

theorem tupleCech_insert_differential {m : ℕ} (k : Fin N)
    (c : (Fin (m + 1) → Fin N) → R) (v : Fin (m + 1) → Fin N) :
    tupleCechInsert k (tupleCechDifferential c) v +
      tupleCechDifferential (tupleCechInsert k c) v = c v := by
  unfold tupleCechInsert tupleCechDifferential
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero, Fin.tail_cons,
    tuple_removeNth_cons_succ, Fin.val_succ]
  have hs : (∑ j : Fin (m + 1), (-1 : R) ^ (j.val + 1) *
      c (Fin.cons k (j.removeNth v))) =
      -(∑ j : Fin (m + 1), (-1 : R) ^ j.val * c (Fin.cons k (j.removeNth v))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring
  rw [hs]
  ring

theorem LaurentWeightSupported.differential {e : Fin N → ℤ} {m : ℕ}
    {c : (Fin m → Fin N) → R} (hc : LaurentWeightSupported e c) :
    LaurentWeightSupported e (tupleCechDifferential c) := by
  intro v hv
  apply Finset.sum_eq_zero
  intro j hj
  rw [hc (j.removeNth v) ?_, mul_zero]
  intro ha
  apply hv
  intro i hi
  obtain ⟨a,ha⟩ := ha i hi
  exact ⟨j.succAbove a,ha⟩

theorem LaurentWeightSupported.insert {e : Fin N → ℤ} {m : ℕ}
    {c : (Fin (m + 1) → Fin N) → R} (hc : LaurentWeightSupported e c)
    (k : Fin N) (hk : 0 ≤ e k) :
    LaurentWeightSupported e (tupleCechInsert k c) := by
  intro v hv
  apply hc
  intro ha
  apply hv
  intro i hi
  obtain ⟨a,ha⟩ := ha i hi
  refine Fin.cases ?_ (fun a ha => ?_) a ha
  · intro ha
    have hki : k = i := by simpa using! ha
    exact False.elim ((not_lt_of_ge hk) (by simpa only [hki] using! hi))
  · exact ⟨a,by simpa using! ha⟩

theorem LaurentWeightSupported.augmentation_zero {e : Fin N → ℤ}
    {c : (Fin 0 → Fin N) → R} (hc : LaurentWeightSupported e c)
    (hne : ∃ i, e i < 0) : ∀ v, c v = 0 := by
  intro v
  apply hc
  intro ha
  obtain ⟨i,hi⟩ := hne
  obtain ⟨a,_⟩ := ha i hi
  exact Fin.elim0 a

end VasiuICM
#print axioms VasiuICM.tupleCech_insert_differential
#print axioms VasiuICM.LaurentWeightSupported.differential
#print axioms VasiuICM.LaurentWeightSupported.insert
#print axioms VasiuICM.LaurentWeightSupported.augmentation_zero
