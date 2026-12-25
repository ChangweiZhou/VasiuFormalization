import RequestProject.Verified.Sl2StringPositionRecovery

/-!
# Recovery in finite sums of based `sl₂` strings

This file formalizes the finite-multiplicity version of the rank-one mechanism
used in corrected AE.3.  Given the supplied multiplicity-labelled based
direct-sum decomposition, the kernel filtrations recover the position inside
each supplied label.  The global `E,F,H` operators alone do not canonically
distinguish isomorphic copies of the same `sl₂` module.

Constructing the labelled integral string decomposition from Vasiu's actual
representation remains an external representation-theoretic/descent input.
-/

namespace VasiuICM

open scoped BigOperators

universe uR uM uL

variable (R : Type uR) [CommRing R] [Nontrivial R]
variable (M : Type uM) [AddCommGroup M] [Module R M]

/-- **Finite based direct sum of standard root-`sl₂` strings in corrected
AE.3.**  `basis` is one global basis indexed by the multiplicity label and the
position in that labelled string.  Common `E,F,H` actions and unit adjacent
coefficients are actual data; no kernel filtration or recovered summand is
stored. -/
structure BasedSl2StringSumData where
  Label : Type uL
  labelFintype : Fintype Label
  labelDecidableEq : DecidableEq Label
  dimension : Label → ℕ
  positiveDimension : ∀ σ, 0 < dimension σ
  basis : Module.Basis (Σ σ, Fin (dimension σ)) R M
  E : Module.End R M
  F : Module.End R M
  H : Module.End R M
  raisingCoefficient : ∀ σ, Fin (dimension σ - 1) → R
  loweringCoefficient : ∀ σ, Fin (dimension σ - 1) → R
  raisingCoefficient_isUnit : ∀ σ i, IsUnit (raisingCoefficient σ i)
  loweringCoefficient_isUnit : ∀ σ i, IsUnit (loweringCoefficient σ i)
  E_action_succ : ∀ σ (i : Fin (dimension σ - 1)),
    E (basis ⟨σ, ⟨i.val, by have := i.isLt; omega⟩⟩) =
      raisingCoefficient σ i •
        basis ⟨σ, ⟨i.val + 1, by have := i.isLt; omega⟩⟩
  E_action_last : ∀ σ,
    E (basis ⟨σ, ⟨dimension σ - 1, by have := positiveDimension σ; omega⟩⟩) = 0
  F_action_zero : ∀ σ,
    F (basis ⟨σ, ⟨0, positiveDimension σ⟩⟩) = 0
  F_action_succ : ∀ σ (i : Fin (dimension σ - 1)),
    F (basis ⟨σ, ⟨i.val + 1, by have := i.isLt; omega⟩⟩) =
      loweringCoefficient σ i •
        basis ⟨σ, ⟨i.val, by have := i.isLt; omega⟩⟩
  H_action : ∀ σ i, ∃ weight : R, H (basis ⟨σ, i⟩) = weight • basis ⟨σ, i⟩

namespace BasedSl2StringSumData

variable {R M} [Nontrivial R]

attribute [instance] labelFintype labelDecidableEq

/-- The labelled string summand in the finite direct sum occurring in corrected
AE.3. -/
noncomputable def stringSubmodule (D : BasedSl2StringSumData R M) (σ : D.Label) : Submodule R M :=
  Submodule.span R (D.basis '' {i | i.1 = σ})

/-- **Position inside a supplied labelled finite root-`sl₂` string sum.**
The supplied `stringSubmodule σ` retains the multiplicity label; the two kernel
factors recover only the position within that supplied label. -/
noncomputable def positionSubmodule (D : BasedSl2StringSumData R M)
    (σ : D.Label) (r : Fin (D.dimension σ)) : Submodule R M :=
  D.stringSubmodule σ ⊓ LinearMap.ker (D.E ^ (D.dimension σ - r.val)) ⊓
    LinearMap.ker (D.F ^ (r.val + 1))

/-- **Finite-string-sum position recovery in corrected AE.3.**  Given the
supplied labelled direct-sum decomposition, the kernel filtrations recover the
position inside label `σ`, namely its one global basis line. -/
theorem positionSubmodule_eq_span_singleton
    (D : BasedSl2StringSumData R M) (σ : D.Label)
    (r : Fin (D.dimension σ)) :
    D.positionSubmodule σ r = Submodule.span R {D.basis ⟨σ, r⟩} := by
  -- Helper: E^j (basis ⟨σ, r⟩) for j < dim σ - r
  have E_pow_aux : ∀ (r : Fin (D.dimension σ)) (j : ℕ), r.val + j < D.dimension σ →
      ∀ (i : Fin j), r.val + i.val < D.dimension σ - 1 := by
    intro r j hj i
    have hri : r.val + i.val < r.val + j := Nat.add_lt_add_left i.isLt _
    omega
  have E_pow_basis : ∀ (r : Fin (D.dimension σ)) (j : ℕ) (hj : r.val + j < D.dimension σ),
      (D.E ^ j) (D.basis ⟨σ, r⟩) =
        (∏ i : Fin j, D.raisingCoefficient σ ⟨r.val + i.val, E_pow_aux r j hj i⟩) •
        D.basis (Sigma.mk σ ⟨r.val + j, by omega⟩) := by
    intro r j hj
    induction j generalizing r with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply]
      have hr : r.val < D.dimension σ - 1 := by omega
      rw [D.E_action_succ σ ⟨r.val, hr⟩]
      rw [map_smul]
      have hr2 : r.val + 1 < D.dimension σ := by omega
      have h2 : (⟨r.val + 1, hr2⟩ : Fin (D.dimension σ)).val + k < D.dimension σ := by simp; omega
      rw [ih ⟨r.val + 1, hr2⟩ h2]
      rw [smul_smul]
      have heq : (⟨r.val + 1, hr2⟩ : Fin (D.dimension σ)).val + k = r.val + (k + 1) := by simp; omega
      simp only [heq]
      rw [mul_comm]
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, add_zero]
      rw [mul_comm]
      have h2 : ∀ x : Fin k, D.raisingCoefficient σ ⟨↑r + 1 + ↑x, E_pow_aux ⟨↑r + 1, hr2⟩ k h2 x⟩ =
                      D.raisingCoefficient σ ⟨↑r + ↑x.succ, by
            have := E_pow_aux ⟨↑r + 1, hr2⟩ k h2 x
            simp only [Fin.val_mk, Fin.val_succ] at this ⊢
            omega⟩ := by
        intro x
        congr 1
        simp only [Fin.val_succ]
        ring_nf
      simp_rw [h2]
  have F_pow_basis : ∀ (σ : D.Label) (j : Fin (D.dimension σ)) (k : ℕ) (hk : k ≤ j.val),
      (D.F ^ k) (D.basis ⟨σ, j⟩) =
        (∏ i : Fin k, D.loweringCoefficient σ ⟨j.val - i.val - 1, by omega⟩) •
        D.basis (Sigma.mk σ ⟨j.val - k, by omega⟩) := by
    intro σ j k hk
    induction k generalizing j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Module.End.mul_apply]
      have hj_pos : j.val > 0 := by omega
      have hj_eq : j.val = j.val - 1 + 1 := by omega
      have hj_eq' : j = ⟨j.val - 1 + 1, by omega⟩ := Fin.ext hj_eq
      conv_lhs => rw [hj_eq', D.F_action_succ σ ⟨j.val - 1, by omega⟩]
      rw [map_smul]
      have hm_le : m ≤ j.val - 1 := by omega
      rw [ih ⟨j.val - 1, by omega⟩ hm_le]
      rw [smul_smul]
      rw [mul_comm]
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, add_zero]
      rw [mul_comm]
      have heq1 : j.val - 0 - 1 = j.val - 1 := by omega
      have heq2 : ∀ x : Fin m, j.val - x.succ.val - 1 = j.val - 1 - x.val - 1 := by
        intro x; simp; omega
      have heq3 : j.val - 1 - m = j.val - (m + 1) := by omega
      simp_rw [heq1, heq2, heq3]
  apply le_antisymm
  · -- positionSubmodule ⊆ span
    intro x hx
    -- Gather membership conditions
    have hx_str : x ∈ D.stringSubmodule σ := hx.1.1
    have hx_ker_E : x ∈ LinearMap.ker (D.E ^ (D.dimension σ - r.val)) := hx.1.2
    have hx_ker_F : x ∈ LinearMap.ker (D.F ^ (r.val + 1)) := hx.2
    -- x ∈ span of basis elements with label σ
    have hx_span : x ∈ Submodule.span R (Set.range fun j : Fin (D.dimension σ) => D.basis ⟨σ, j⟩) := by
      rw [stringSubmodule] at hx_str
      refine Submodule.span_mono ?_ hx_str
      intro y hy
      rw [Set.mem_image] at hy
      obtain ⟨⟨τ, j⟩, hτ, rfl⟩ := hy
      simp only [Set.mem_setOf_eq] at hτ
      subst hτ
      exact ⟨j, rfl⟩
    -- Extract coefficients from hx_span
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
    obtain ⟨c, hc⟩ := hx_span
    -- x = ∑ j, c j • basis ⟨σ, j⟩
    -- E^(dim σ - r) (basis ⟨σ, j⟩) = 0 iff j ≥ r
    have hE_kill_ge : ∀ j : Fin (D.dimension σ), r.val ≤ j.val →
        (D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, j⟩) = 0 := by
      intro j hrj
      -- E^(dim σ - j) (basis ⟨σ, j⟩) = 0, and dim σ - r ≥ dim σ - j
      have hk_ge : D.dimension σ - r.val ≥ D.dimension σ - j.val := by omega
      -- First prove E^(dim σ - j) (basis ⟨σ, j⟩) = 0
      have hE_dim_minus_j : (D.E ^ (D.dimension σ - j.val)) (D.basis ⟨σ, j⟩) = 0 := by
        -- E^(dim σ - j - 1) (basis ⟨σ, j⟩) = (scalar) • basis ⟨σ, dim σ - 1⟩
        have h1 : D.dimension σ - j.val = (D.dimension σ - j.val - 1) + 1 := by omega
        rw [h1, pow_succ', Module.End.mul_apply]
        -- Need: (D.E ^ (dim σ - j - 1)) (basis ⟨σ, j⟩) is a multiple of basis at top
        have hj_plus : j.val + (D.dimension σ - j.val - 1) = D.dimension σ - 1 := by omega
        have hj_plus_lt : j.val + (D.dimension σ - j.val - 1) < D.dimension σ := by omega
        rw [E_pow_basis j (D.dimension σ - j.val - 1) hj_plus_lt]
        have heq : (⟨j.val + (D.dimension σ - j.val - 1), hj_plus_lt⟩ : Fin (D.dimension σ)) = ⟨D.dimension σ - 1, by omega⟩ := Fin.ext hj_plus
        rw [heq]
        rw [map_smul, D.E_action_last σ, smul_zero]
      -- Now E^(dim σ - r) = E^(dim σ - r - (dim σ - j)) * E^(dim σ - j)
      have hadd : D.dimension σ - r.val = (D.dimension σ - r.val - (D.dimension σ - j.val)) + (D.dimension σ - j.val) := by omega
      rw [hadd, pow_add]
      simp [hE_dim_minus_j]
    -- F^(r+1) (basis ⟨σ, j⟩) = 0 iff j < r+1
    have hF_kill_aux : ∀ j : ℕ, (hj : j < D.dimension σ) → (D.F ^ (j + 1)) (D.basis ⟨σ, ⟨j, hj⟩⟩) = 0 := by
      intro j hj
      induction j with
      | zero => simp [D.F_action_zero]
      | succ n ih =>
        have hle : n + 1 < D.dimension σ := hj
        have hn : n < D.dimension σ - 1 := by omega
        have hn' : n < D.dimension σ := by omega
        rw [pow_succ, Module.End.mul_apply]
        conv_lhs => rw [D.F_action_succ σ ⟨n, hn⟩]
        rw [LinearMap.map_smul]
        have hi : (D.F ^ (n + 1)) (D.basis ⟨σ, ⟨n, hn'⟩⟩) = 0 := ih hn'
        simp [hi]
    have hF_kill_lt : ∀ j : Fin (D.dimension σ), j.val < r.val + 1 →
        (D.F ^ (r.val + 1)) (D.basis ⟨σ, j⟩) = 0 := by
      intro j hj
      -- F^(j+1) (basis ⟨σ, j⟩) = 0, and r+1 > j
      have hF_j_plus_1 : (D.F ^ (j.val + 1)) (D.basis ⟨σ, j⟩) = 0 := hF_kill_aux j.val j.isLt
      have hadd : r.val + 1 = (r.val + 1 - (j.val + 1)) + (j.val + 1) := by omega
      rw [hadd, pow_add]
      simp [hF_j_plus_1]
    -- From hx_ker_E: E^(dim σ - r) x = 0
    have hc_E : (D.E ^ (D.dimension σ - r.val)) x = 0 := LinearMap.mem_ker.mp hx_ker_E
    rw [← hc] at hc_E
    simp [map_sum, map_smul] at hc_E
    -- From hx_ker_F: F^(r+1) x = 0
    have hc_F : (D.F ^ (r.val + 1)) x = 0 := LinearMap.mem_ker.mp hx_ker_F
    rw [← hc] at hc_F
    simp [map_sum, map_smul] at hc_F
    -- E^(dim-r) maps basis_j (for j < r) to a nonzero scalar times basis_{j + (dim-r)}
    have hE_map_lt_r : ∀ (j : Fin (D.dimension σ)) (hj_lt_r : j.val < r.val),
        ∃ a : R, IsUnit a ∧ (D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, j⟩) = a • D.basis ⟨σ, ⟨j.val + (D.dimension σ - r.val), by
          omega⟩⟩ := by
      intro j hj_lt_r
      have hj_sum : j.val + (D.dimension σ - r.val) < D.dimension σ := by
        omega
      let a := ∏ i : Fin (D.dimension σ - r.val), D.raisingCoefficient σ ⟨j.val + i.val, E_pow_aux j (D.dimension σ - r.val) hj_sum i⟩
      have ha_unit : IsUnit a := by simp [a, D.raisingCoefficient_isUnit]
      use a
      exact ⟨ha_unit, by rw [E_pow_basis j (D.dimension σ - r.val) hj_sum]⟩
    -- Show c j = 0 for j < r using hc_E and linear independence
    have hc_lt_r : ∀ j : Fin (D.dimension σ), j.val < r.val → c j = 0 := by
      intro j hj_lt_r
      -- Rewrite hc_E using E_pow_basis for all j < r
      have hc_E' : ∑ k ∈ Finset.univ.filter (fun k => k.val < r.val), c k • (D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, k⟩) = 0 := by
        have : ∑ k : Fin (D.dimension σ), c k • (D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, k⟩) =
               ∑ k ∈ Finset.univ.filter (fun k => k.val < r.val), c k • (D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, k⟩) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k.val < r.val
          · simp [hk]
          · simp [hk, hE_kill_ge k (not_lt.mp hk)]
        rw [← this]
        exact hc_E
      -- Now use linear independence
      -- Apply D.basis.repr to hc_E'
      have hrepr : D.basis.repr (∑ k ∈ Finset.univ.filter (fun k => k.val < r.val), c k • (D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, k⟩)) = 0 := by
        rw [hc_E']; exact D.basis.repr.map_zero
      -- Use linearity of repr
      have hrepr_eq : ∑ k ∈ Finset.univ.filter (fun k => k.val < r.val), c k • D.basis.repr ((D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, k⟩)) = 0 := by
        rw [← hrepr]
        simp [map_sum]
      -- The representation of E^(dim-r)(basis_j) is a scalar multiple of single ⟨σ, j + (dim-r)⟩
      obtain ⟨a, ha_unit, ha_eq⟩ := hE_map_lt_r j hj_lt_r
      have hj_sum : j.val + (D.dimension σ - r.val) < D.dimension σ := by
        omega
      -- D.basis.repr (E^(dim-r)(basis_j)) = a • single ⟨σ, j + (dim-r)⟩ 1
      have hrepr_j : D.basis.repr ((D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, j⟩)) = a • Finsupp.single (⟨σ, ⟨j.val + (D.dimension σ - r.val), hj_sum⟩⟩) 1 := by
        rw [ha_eq]
        simp [Finsupp.smul_single]
      -- Apply the repr to the sum and look at coefficient at ⟨σ, j + (dim-r)⟩
      have hcoeff : (∑ k ∈ Finset.univ.filter (fun k => k.val < r.val), c k • D.basis.repr ((D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, k⟩))) ⟨σ, ⟨j.val + (D.dimension σ - r.val), hj_sum⟩⟩ = 0 := by
        rw [hrepr_eq]; rfl
      -- Evaluate the sum at the specific index
      simp [Finsupp.smul_apply, Finsupp.sum_apply] at hcoeff
      -- Only the term k = j contributes
      have hj_in_filter : j ∈ Finset.univ.filter (fun k => k.val < r.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt_r⟩
      -- Split the sum
      rw [Finset.sum_eq_single j] at hcoeff
      · -- The j term: c j • a
        simp [hrepr_j] at hcoeff
        have : c j * a = 0 := hcoeff
        exact ha_unit.mul_left_eq_zero.mp (mul_comm (c j) a ▸ this)
      · intro k hk_mem hk_ne_j
        have hk_lt : k.val < r.val := Finset.mem_filter.mp hk_mem |>.2
        have hk_sum : k.val + (D.dimension σ - r.val) < D.dimension σ := by
          omega
        have hk_ne_j' : (⟨k.val + (D.dimension σ - r.val), hk_sum⟩ : Fin (D.dimension σ)) ≠ ⟨j.val + (D.dimension σ - r.val), hj_sum⟩ := by
          simp
          intro h
          apply hk_ne_j
          exact Fin.ext (by omega)
        obtain ⟨ak, hak_unit, hak_eq⟩ := hE_map_lt_r k hk_lt
        have hrepr_k : D.basis.repr ((D.E ^ (D.dimension σ - r.val)) (D.basis ⟨σ, k⟩)) = ak • Finsupp.single (⟨σ, ⟨k.val + (D.dimension σ - r.val), hk_sum⟩⟩) 1 := by
          rw [hak_eq]
          simp [Finsupp.smul_single]
        simp [hrepr_k, Finsupp.smul_apply, Finsupp.single_apply, hk_ne_j']
      · intro hj_not_in
        exact False.elim (hj_not_in hj_in_filter)
    -- Show c j = 0 for j > r using hc_F and linear independence
    have hc_ge_r : ∀ j : Fin (D.dimension σ), r.val < j.val → c j = 0 := by
      intro j hj_gt_r
      -- F^(r+1) maps basis_j (for j > r) to a nonzero scalar times basis_{j - (r+1)}
      have hF_map_gt_r : ∀ (j : Fin (D.dimension σ)) (hj_gt_r : r.val < j.val),
          ∃ b : R, IsUnit b ∧ (D.F ^ (r.val + 1)) (D.basis ⟨σ, j⟩) = b • D.basis ⟨σ, ⟨j.val - (r.val + 1), by
            omega⟩⟩ := by
        intro j hj_gt_r
        have hj_ge : j.val ≥ r.val + 1 := hj_gt_r
        rw [F_pow_basis σ j (r.val + 1) hj_ge]
        let b := ∏ i : Fin (r.val + 1), D.loweringCoefficient σ ⟨j.val - i.val - 1, by omega⟩
        exact ⟨b, by simp [b, D.loweringCoefficient_isUnit], rfl⟩
      -- Apply similar argument with hc_F
      have hc_F_filter : ∑ k ∈ Finset.univ.filter (fun k => r.val < k.val), c k • (D.F ^ (r.val + 1)) (D.basis ⟨σ, k⟩) = 0 := by
        have hsum_eq : ∑ k : Fin (D.dimension σ), c k • (D.F ^ (r.val + 1)) (D.basis ⟨σ, k⟩) =
               ∑ k ∈ Finset.univ.filter (fun k => r.val < k.val), c k • (D.F ^ (r.val + 1)) (D.basis ⟨σ, k⟩) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : r.val < k.val
          · simp [hk]
          · simp [hk, hF_kill_lt k (by omega)]
        rw [← hsum_eq]
        exact hc_F
      have hrepr_F : D.basis.repr (∑ k ∈ Finset.univ.filter (fun k => r.val < k.val), c k • (D.F ^ (r.val + 1)) (D.basis ⟨σ, k⟩)) = 0 := by
        rw [hc_F_filter]; exact D.basis.repr.map_zero
      have hrepr_eq_F : ∑ k ∈ Finset.univ.filter (fun k => r.val < k.val), c k • D.basis.repr ((D.F ^ (r.val + 1)) (D.basis ⟨σ, k⟩)) = 0 := by
        rw [← hrepr_F]
        simp [map_sum]
      -- For j > r, get the representation
      obtain ⟨b, hb_unit, hb_eq⟩ := hF_map_gt_r j hj_gt_r
      have hj_diff : j.val - (r.val + 1) < D.dimension σ := by omega
      have hrepr_j_F : D.basis.repr ((D.F ^ (r.val + 1)) (D.basis ⟨σ, j⟩)) = b • Finsupp.single (⟨σ, ⟨j.val - (r.val + 1), hj_diff⟩⟩) 1 := by
        rw [hb_eq]
        simp [Finsupp.smul_single]
      have hcoeff_F : (∑ k ∈ Finset.univ.filter (fun k => r.val < k.val), c k • D.basis.repr ((D.F ^ (r.val + 1)) (D.basis ⟨σ, k⟩))) ⟨σ, ⟨j.val - (r.val + 1), hj_diff⟩⟩ = 0 := by
        rw [hrepr_eq_F]; rfl
      simp [Finsupp.smul_apply, Finsupp.sum_apply] at hcoeff_F
      have hj_in_filter_F : j ∈ Finset.univ.filter (fun k => r.val < k.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_gt_r⟩
      rw [Finset.sum_eq_single j] at hcoeff_F
      · simp [hrepr_j_F] at hcoeff_F
        exact hb_unit.mul_left_eq_zero.mp (mul_comm (c j) b ▸ hcoeff_F)
      · intro k hk_mem hk_ne_j
        have hk_gt : r.val < k.val := Finset.mem_filter.mp hk_mem |>.2
        have hk_diff : k.val - (r.val + 1) ≠ j.val - (r.val + 1) := by omega
        have hk_diff' : (⟨k.val - (r.val + 1), by omega⟩ : Fin (D.dimension σ)) ≠ ⟨j.val - (r.val + 1), hj_diff⟩ := by
          simp
          omega
        obtain ⟨bk, hb_unit, hb_eq⟩ := hF_map_gt_r k hk_gt
        have hrepr_k_F : D.basis.repr ((D.F ^ (r.val + 1)) (D.basis ⟨σ, k⟩)) = bk • Finsupp.single (⟨σ, ⟨k.val - (r.val + 1), by omega⟩⟩) 1 := by
          rw [hb_eq]
          simp [Finsupp.smul_single]
        simp [hrepr_k_F, Finsupp.smul_apply, Finsupp.single_apply, hk_diff']
      · intro hj_not_in
        exact False.elim (hj_not_in hj_in_filter_F)
    -- Combine: c j = 0 for j ≠ r, so x = c r • basis ⟨σ, r⟩
    have hx_eq : x = c r • D.basis ⟨σ, r⟩ := by
      rw [← hc]
      rw [Finset.sum_eq_single r]
      · intro j hj_mem hj_ne_r
        by_cases hj_lt : j.val < r.val
        · rw [hc_lt_r j hj_lt]
          simp
        · push_neg at hj_lt
          have hj_gt : r.val < j.val := lt_of_le_of_ne hj_lt (by rintro h; exact hj_ne_r (Fin.ext h.symm))
          rw [hc_ge_r j hj_gt]
          simp
      · simp
    rw [hx_eq]
    simp [Submodule.mem_span_singleton]
  · -- span ⊆ positionSubmodule
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rw [hx]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- ∈ stringSubmodule σ
      exact Submodule.subset_span ⟨⟨σ, r⟩, rfl, rfl⟩
    · -- ∈ ker(E^(dim σ - r))
      simp [LinearMap.mem_ker]
      -- E^(dim σ - r) (basis ⟨σ, r⟩) = 0 because E raises and r + (dim σ - r) = dim σ ≥ dim σ
      have hdim : r.val < D.dimension σ := r.isLt
      -- Now use E_pow_basis to show E^(dim σ - r - 1) (basis ⟨σ, r⟩) is a scalar multiple of basis at top
      have htop : r.val + (D.dimension σ - r.val - 1) = D.dimension σ - 1 := by omega
      have hlt : r.val + (D.dimension σ - r.val - 1) < D.dimension σ := by omega
      rw [show D.dimension σ - r.val = (D.dimension σ - r.val - 1) + 1 by omega, pow_succ', Module.End.mul_apply]
      rw [E_pow_basis r (D.dimension σ - r.val - 1) hlt]
      have heq : (⟨r.val + (D.dimension σ - r.val - 1), hlt⟩ : Fin (D.dimension σ)) = ⟨D.dimension σ - 1, by omega⟩ := Fin.ext htop
      rw [heq]
      rw [map_smul, D.E_action_last σ, smul_zero]
    · -- ∈ ker(F^(r+1))
      simp [LinearMap.mem_ker]
      -- F^(r+1) (basis ⟨σ, r⟩) = 0 because F lowers position and r + 1 > r
      have hkill : ∀ (j : ℕ) (hj : j < D.dimension σ), (D.F ^ (j + 1)) (D.basis ⟨σ, ⟨j, hj⟩⟩) = 0 := by
        intro j hj
        induction j with
        | zero => simp [D.F_action_zero]
        | succ n ih =>
          have hle : n + 1 < D.dimension σ := hj
          have hn : n < D.dimension σ - 1 := by omega
          have hn' : n < D.dimension σ := by omega
          rw [pow_succ, Module.End.mul_apply]
          conv_lhs => rw [D.F_action_succ σ (Fin.mk n hn)]
          rw [LinearMap.map_smul]
          have hi : (D.F ^ (n + 1)) (D.basis ⟨σ, ⟨n, hn'⟩⟩) = 0 := ih (Nat.lt_of_succ_lt hj)
          simp [hi]
      exact hkill r.val r.isLt

/-- **Finite direct-sum adapter for one standard root `sl₂` in corrected
AE.3.**  Given the supplied labelled direct-sum decomposition, kernel
filtrations recover the position inside each supplied multiplicity label.  This
does not canonically recover labels from the global operators alone. -/
noncomputable def sl2StringSum_positionDecomposition
    (D : BasedSl2StringSumData R M) :
    ((i : Σ σ, Fin (D.dimension σ)) → D.positionSubmodule i.1 i.2) ≃ₗ[R] M := by
  -- Build linear equivalence via the basis
  -- Each positionSubmodule is span R {basis i}, so elements are scalar multiples of basis i
  -- Define the forward map: sum of all components
  let fwd : ((i : Σ σ, Fin (D.dimension σ)) → D.positionSubmodule i.1 i.2) →ₗ[R] M :=
    { toFun := fun f => ∑ i : Σ σ, Fin (D.dimension σ), (f i).1
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  let bwd : M →ₗ[R] ((i : Σ σ, Fin (D.dimension σ)) → D.positionSubmodule i.1 i.2) :=
    { toFun := fun m i => ⟨(D.basis.repr m i) • D.basis i, by
        rw [positionSubmodule_eq_span_singleton D i.1 i.2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
      map_add' := fun m n => by
        ext i
        simp [D.basis.repr.map_add]
        rw [add_smul]
      map_smul' := fun c m => by
        ext i
        simp [smul_smul] }
  refine LinearEquiv.ofLinear fwd bwd ?_ ?_
  · -- fwd ∘ₗ bwd = id: for any m, ∑ i, (basis.repr m i) • basis i = m
    apply LinearMap.ext
    intro m
    show ∑ i : Σ σ, Fin (D.dimension σ), (D.basis.repr m i) • D.basis i = m
    exact D.basis.sum_repr m
  · -- bwd ∘ₗ fwd = id: for any f, bwd (fwd f) = f
    apply LinearMap.ext
    intro f
    ext i
    -- Need to show: (bwd (fwd f)) i = f i
    -- bwd (fwd f) i = ⟨(basis.repr (fwd f) i) • basis i, _⟩
    -- where fwd f = ∑ j, (f j).1
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
    -- Goal: ↑(bwd (fwd f) i) = ↑(f i)
    -- bwd (fwd f) i = ⟨(basis.repr (fwd f) i) • basis i, _⟩
    -- where fwd f = ∑ j, (f j).1
    -- So we need: (basis.repr (∑ j, (f j).1) i) • basis i = (f i).1
    -- Key: f i ∈ positionSubmodule i = span R {basis i}, so f i = (basis.repr (f i) i) • basis i
    have hf_span : (f i).1 ∈ Submodule.span R {D.basis i} := by
      rw [← positionSubmodule_eq_span_singleton D i.1 i.2]
      exact (f i).prop
    -- This means f i = c • basis i for some c
    rcases Submodule.mem_span_singleton.mp hf_span with ⟨c, hc⟩
    -- So repr (f i) j = repr (c • basis i) j = c * δ_{j,i}
    have hf_repr : ∀ j, (D.basis.repr (f i)) j = if j = i then c else 0 := by
      intro j
      rw [← hc]
      simp [D.basis.repr_self, Finsupp.single_apply]
      all_goals (congr 1; simp [eq_comm])
    -- Now show (basis.repr (∑ j, (f j).1) i) • basis i = c • basis i = (f i).1
    have h_fwd_repr : (∑ x : Σ σ, Fin (D.dimension σ), D.basis.repr ↑(f x)) i = c := by
      -- Finsupp.sum_apply: (∑ x, g x) i = ∑ x, g x i
      simp only [Finset.sum_apply']
      symm
      -- (D.basis.repr (f i)) i = c by hf_repr
      have hi_eq : (D.basis.repr ↑(f i)) i = c := by simp [hf_repr]
      rw [← hi_eq]
      -- For each k, (f k).1 ∈ span R {basis k}, so (basis.repr (f k)) i = 0 if k ≠ i
      symm
      apply Finset.sum_eq_single i
      · intro j _ hj_ne_i
        have hfj_span : (f j).1 ∈ Submodule.span R {D.basis j} := by
          rw [← positionSubmodule_eq_span_singleton D j.1 j.2]
          exact (f j).prop
        rcases Submodule.mem_span_singleton.mp hfj_span with ⟨cj, hcj⟩
        have hj_repr : (D.basis.repr (f j)) i = if i = j then cj else 0 := by
          rw [← hcj]
          simp [D.basis.repr_self, Finsupp.single_apply]
          all_goals simp [eq_comm]
        rw [hj_repr]
        simp [hj_ne_i.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    show (D.basis.repr (∑ j : Σ σ, Fin (D.dimension σ), (f j).1) i) • D.basis i = (f i).1
    rw [map_sum, h_fwd_repr, hc]

end BasedSl2StringSumData
end VasiuICM

#print axioms VasiuICM.BasedSl2StringSumData.positionSubmodule_eq_span_singleton
#print axioms VasiuICM.BasedSl2StringSumData.sl2StringSum_positionDecomposition
