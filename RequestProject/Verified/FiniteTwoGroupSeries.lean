import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow

/-!
# Finite `2`-group index-two subnormal series (protocol §7, deliverable 10)

Vasiu's `GST` argument uses finite quotients of a profinite group whose elements
have bounded `2`-power order.  The key group-theoretic input is that a finite
`2`-group `G` admits a **subnormal series with index-two steps**

`G = G₀ ▷ G₁ ▷ ⋯ ▷ Gₙ = 1`,   with `[Gᵢ : Gᵢ₊₁] = 2` and `Gᵢ₊₁ ◁ Gᵢ`.

This file proves that statement (deliverable 10), using Mathlib's first-Sylow
generalization `Sylow.exists_subgroup_card_pow_succ` to build an ascending chain
of subgroups of orders `2⁰, 2¹, …, 2ⁿ`, and `Subgroup.normal_of_index_eq_two`
(index-two subgroups are always normal) for the normality of each step.
-/

namespace VasiuICM.Verified

open scoped Pointwise

/-
**A finite `2`-group has an index-two subnormal series** (protocol §7,
deliverable 10).

For a finite group `G` of order `2 ^ n`, there is a chain of subgroups
`H : ℕ → Subgroup G` with `H 0 = ⊤`, `H n = ⊥`, and for each `i < n`:

* `H (i+1) ≤ H i`;
* `H (i+1)` is normal in `H i` (as a subgroup of the subtype), i.e.
  `(H (i+1)).subgroupOf (H i)` is `Normal`; and
* the relative index `[H i : H (i+1)] = 2`.

This is the finite `2`-group subnormal series `G = G₀ ▷ ⋯ ▷ Gₙ = 1` with
index-two quotients.
-/
theorem finite_twoGroup_has_indexTwo_subnormalSeries
    {G : Type*} [Group G] [Finite G] {n : ℕ} (hG : Nat.card G = 2 ^ n) :
    ∃ H : ℕ → Subgroup G,
      H 0 = ⊤ ∧ H n = ⊥ ∧
      ∀ i, i < n → (H (i + 1) ≤ H i ∧
        ((H (i + 1)).subgroupOf (H i)).Normal ∧
        (H (i + 1)).relIndex (H i) = 2) := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ → Subgroup G, H 0 = ⊥ ∧ (∀ j ≤ n, Nat.card (H j) = 2 ^ j) ∧ (∀ j < n, H j ≤ H (j + 1)) := by
    -- We'll use induction to construct the chain of subgroups.
    have h_chain : ∀ m ≤ n, ∃ H : ℕ → Subgroup G, H 0 = ⊥ ∧ (∀ j ≤ m, Nat.card (H j) = 2 ^ j) ∧ (∀ j < m, H j ≤ H (j + 1)) := by
      intro m hm
      induction' m with m ih;
      · refine' ⟨ fun _ => ⊥, _, _, _ ⟩ <;> simp +decide;
      · obtain ⟨ H, hH₁, hH₂, hH₃ ⟩ := ih ( Nat.le_of_succ_le hm );
        -- By Sylow's theorems, there exists a subgroup $K$ of $G$ such that $H m \leq K$ and $|K| = 2^{m+1}$.
        obtain ⟨K, hK₁, hK₂⟩ : ∃ K : Subgroup G, H m ≤ K ∧ Nat.card K = 2 ^ (m + 1) := by
          convert Sylow.exists_subgroup_card_pow_succ ( show 2 ^ ( m + 1 ) ∣ Nat.card G from hG.symm ▸ pow_dvd_pow _ hm ) ( show Nat.card ( H m ) = 2 ^ m from hH₂ m le_rfl ) using 1;
          grind;
        refine' ⟨ fun j => if j ≤ m then H j else K, _, _, _ ⟩ <;> simp_all +decide; all_goals grind;
    exact h_chain n le_rfl;
  refine' ⟨ fun i => H ( n - i ), _, _, _ ⟩ <;> simp_all +decide;
  · exact Subgroup.eq_top_of_card_eq _ ( by aesop );
  · intro i hi
    have h_sub : H (n - (i + 1)) ≤ H (n - i) := by
      grind +qlia
    have h_index : (H (n - (i + 1))).relIndex (H (n - i)) = 2 := by
      have h_card : Nat.card (H (n - i)) = 2 * Nat.card (H (n - (i + 1))) := by
        rw [ hH.2.1 _ ( Nat.sub_le _ _ ), hH.2.1 _ ( Nat.sub_le _ _ ) ] ; rw [ ← pow_succ' ] ; rw [ tsub_add_eq_add_tsub ( by linarith ) ] ; simp +decide ;
      have := Subgroup.index_mul_card ( H ( n - ( i + 1 ) ) |> Subgroup.subgroupOf <| H ( n - i ) );
      have h_card_sub : Nat.card ((H (n - (i + 1))).subgroupOf (H (n - i))) = Nat.card (H (n - (i + 1))) := by
        rw [ Nat.card_congr ];
        exact ⟨ fun x => ⟨ x.val, x.property ⟩, fun x => ⟨ ⟨ x.val, h_sub x.property ⟩, x.property ⟩, fun x => rfl, fun x => rfl ⟩;
      nlinarith! [ show 0 < Nat.card ( H ( n - ( i + 1 ) ) ) from Nat.card_pos ]
    have h_normal : (H (n - (i + 1))).subgroupOf (H (n - i)) |>.Normal := by
      apply_rules [ Subgroup.normal_of_index_eq_two ]
    exact ⟨h_sub, h_normal, h_index⟩

end VasiuICM.Verified